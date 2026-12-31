//! Native files: C and Objective-C of the user and of the standard library.
//! They are compiled in parallel and their objects are cached.
mod cache;
mod deps;
mod hash;
mod inputs;
mod scan;
mod store;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use crate::diagnostics::CompileError;

use super::embedded::Unit;
use super::output::{Staged, Workdir};
use super::toolchain::Toolchain;
use cache::Cache;

enum Source<'a> {
    Unit(&'a Unit),
    File(&'a Path),
}

/// Objects of this build. What the cache holds is copied, so that the linker
/// reads what was checked.
pub(super) struct Natives(Vec<Staged>);

/// Separates files to compile from objects and archives for the linker.
pub(super) fn split(files: &[PathBuf]) -> (Vec<&Path>, Vec<&Path>) {
    files.iter().map(PathBuf::as_path).partition(|f| {
        let ext = f.extension().and_then(|e| e.to_str()).unwrap_or("");
        matches!(ext, "c" | "m" | "mm" | "cc" | "cpp" | "cxx" | "C")
    })
}

impl Natives {
    pub fn build(cc: &Toolchain, units: &[Unit], files: &[&Path]) -> Result<Self, CompileError> {
        let sources: Vec<Source> =
            units.iter().map(Source::Unit).chain(files.iter().copied().map(Source::File)).collect();
        if sources.is_empty() {
            return Ok(Self(Vec::new()));
        }
        let cache = Cache::open(cc);
        let next = AtomicUsize::new(0);
        let results: Vec<Mutex<Option<Result<Staged, CompileError>>>> =
            sources.iter().map(|_| Mutex::new(None)).collect();
        let jobs = std::thread::available_parallelism().map_or(2, |n| n.get()).min(sources.len());
        std::thread::scope(|scope| {
            for _ in 0..jobs {
                scope.spawn(|| {
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(source) = sources.get(i) else { break };
                        *results[i].lock().unwrap() = Some(object(cc, cache.as_ref(), source));
                    }
                });
            }
        });
        let objects = results.into_iter().map(|r| r.into_inner().unwrap().expect("every source was built"));
        objects.collect::<Result<_, _>>().map(Self)
    }

    pub fn paths(&self) -> impl Iterator<Item = &Path> {
        self.0.iter().map(Staged::path)
    }
}

fn object(cc: &Toolchain, cache: Option<&Cache>, source: &Source) -> Result<Staged, CompileError> {
    match (source, cache) {
        (Source::File(path), None) => compile(cc, path, &[]),
        (Source::File(path), Some(cache)) => cached(cc, &cache.entry(cc, path, None), path),
        (Source::Unit(unit), _) => match cache.and_then(|cache| Some((cache, cache.unit(unit)?))) {
            Some((cache, path)) => cached(cc, &cache.entry(cc, &path, Some(&path)), &path),
            None => {
                let work = Workdir::new()?;
                compile(cc, &work.write(&format!("{}.c", unit.name), unit.source)?, &[])
            }
        },
    }
}

fn cached(cc: &Toolchain, entry: &cache::Entry, path: &Path) -> Result<Staged, CompileError> {
    if let Some(object) = entry.lookup() {
        return Staged::new(&std::env::temp_dir(), "o", &object);
    }
    let list = Staged::new(&std::env::temp_dir(), "d", &[])?;
    let Some(inputs) = entry.inputs(cc, path, list.path()) else {
        return compile(cc, path, &[]);
    };
    let object = compile(cc, path, &["-MD".as_ref(), "-MF".as_ref(), list.path().as_os_str()])?;
    // Without it the next build compiles again.
    let _ = entry.store(object.path(), &inputs, list.path());
    Ok(object)
}

fn compile(cc: &Toolchain, source: &Path, extra: &[&std::ffi::OsStr]) -> Result<Staged, CompileError> {
    let out = Staged::new(&std::env::temp_dir(), "o", &[])?;
    let mut cmd = std::process::Command::new(cc.program());
    cmd.args(cc.native_flags()).args(extra).arg(source).arg("-o").arg(out.path());
    cc.run(cmd)?;
    Ok(out)
}
