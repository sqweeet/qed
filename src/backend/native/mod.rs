//! C that is compiled into objects: units of the generated program and native
//! files of the user and of the standard library. They are compiled in parallel
//! and their objects are cached.
mod cache;
mod deps;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use crate::diagnostics::CompileError;

use super::embedded::Unit;
use super::output::{Staged, Workdir};
use super::toolchain::Toolchain;
use cache::Cache;

enum Source<'a> {
    Generated(&'a str),
    Unit(&'a Unit),
    File(&'a Path),
}

enum Object {
    Cached(PathBuf),
    Temporary(Staged),
}

pub(super) struct Natives(Vec<Object>);

/// Separates files to compile from objects and archives for the linker.
pub(super) fn split(files: &[PathBuf]) -> (Vec<&Path>, Vec<&Path>) {
    files.iter().map(PathBuf::as_path).partition(|f| {
        let ext = f.extension().and_then(|e| e.to_str()).unwrap_or("");
        matches!(ext, "c" | "m" | "mm" | "cc" | "cpp" | "cxx" | "C")
    })
}

impl Natives {
    pub fn build(
        cc: &Toolchain, generated: &[String], units: &[Unit], files: &[&Path], work: &Workdir,
    ) -> Result<Self, CompileError> {
        let generated = generated.iter().map(|text| Source::Generated(text));
        let sources: Vec<Source> =
            generated.chain(units.iter().map(Source::Unit)).chain(files.iter().copied().map(Source::File)).collect();
        if sources.is_empty() {
            return Ok(Self(Vec::new()));
        }
        let cache = Cache::open(cc);
        // Long texts first, so that none of them starts when the rest is done.
        let mut order: Vec<usize> = (0..sources.len()).collect();
        order.sort_by_key(|i| match &sources[*i] {
            Source::Generated(text) => std::cmp::Reverse(text.len()),
            _ => std::cmp::Reverse(0),
        });
        let next = AtomicUsize::new(0);
        let results: Vec<Mutex<Option<Result<Object, CompileError>>>> =
            sources.iter().map(|_| Mutex::new(None)).collect();
        let jobs = std::thread::available_parallelism().map_or(2, |n| n.get()).min(sources.len());
        std::thread::scope(|scope| {
            for _ in 0..jobs {
                scope.spawn(|| {
                    loop {
                        let Some(i) = order.get(next.fetch_add(1, Ordering::Relaxed)) else { break };
                        *results[*i].lock().unwrap() = Some(object(cc, cache.as_ref(), &sources[*i], work));
                    }
                });
            }
        });
        let objects = results.into_iter().map(|r| r.into_inner().unwrap().expect("every source was built"));
        objects.collect::<Result<_, _>>().map(Self)
    }

    pub fn paths(&self) -> impl Iterator<Item = &Path> {
        self.0.iter().map(|o| match o {
            Object::Cached(path) => path.as_path(),
            Object::Temporary(file) => file.path(),
        })
    }
}

fn object(cc: &Toolchain, cache: Option<&Cache>, source: &Source, work: &Workdir) -> Result<Object, CompileError> {
    let path = match source {
        Source::Generated(text) => return generated(cc, cache, text, work),
        Source::File(path) => *path,
        Source::Unit(unit) => match cache.and_then(|c| c.unit(unit)) {
            Some(path) => return object(cc, cache, &Source::File(&path), work),
            None => {
                let path = work.write(&format!("{}.c", unit.name), unit.source)?;
                return compile(cc, &path, &[]).map(Object::Temporary);
            }
        },
    };
    let Some(cache) = cache else {
        return compile(cc, path, &[]).map(Object::Temporary);
    };
    let entry = cache.entry(cc, path);
    if let Some(object) = entry.lookup() {
        return Ok(Object::Cached(object));
    }
    let started = std::time::SystemTime::now();
    let list = Staged::new(&std::env::temp_dir(), "d", &[])?;
    let object = compile(cc, path, &["-MD".as_ref(), "-MF".as_ref(), list.path().as_os_str()])?;
    Ok(match entry.store(object.path(), list.path(), started) {
        Some(cached) => Object::Cached(cached),
        None => Object::Temporary(object),
    })
}

/// Generated text includes no file, so it names its object together with the
/// compiler and the flags.
fn generated(cc: &Toolchain, cache: Option<&Cache>, text: &str, work: &Workdir) -> Result<Object, CompileError> {
    let entry = cache.map(|cache| cache.generated(cc, text));
    if let Some(path) = entry.as_ref().and_then(|entry| entry.lookup()) {
        return Ok(Object::Cached(path));
    }
    // gcc writes the name into the object: it has to follow from the text.
    let source = work.write(&format!("{}.c", cache::name_of(text)), text)?;
    let out = Staged::new(&std::env::temp_dir(), "o", &[])?;
    let mut cmd = cc.command();
    cmd.args(cc.generated_flags()).arg("-c").arg(&source).arg("-o").arg(out.path());
    cc.run(cmd)?;
    Ok(match entry.and_then(|entry| entry.store(out.path())) {
        Some(cached) => Object::Cached(cached),
        None => Object::Temporary(out),
    })
}

fn compile(cc: &Toolchain, source: &Path, extra: &[&std::ffi::OsStr]) -> Result<Staged, CompileError> {
    let out = Staged::new(&std::env::temp_dir(), "o", &[])?;
    let mut cmd = std::process::Command::new(cc.program());
    cmd.args(cc.native_flags()).args(extra).arg(source).arg("-o").arg(out.path());
    cc.run(cmd)?;
    Ok(out)
}
