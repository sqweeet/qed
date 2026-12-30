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
    /// Compiled by an earlier build.
    Found(PathBuf),
    /// Compiled now and kept for later builds.
    Cached(PathBuf),
    Temporary(Staged),
}

impl Object {
    fn path(&self) -> &Path {
        match self {
            Object::Found(path) | Object::Cached(path) => path,
            Object::Temporary(file) => file.path(),
        }
    }
}

pub(super) struct Natives<'a> {
    sources: Vec<Source<'a>>,
    objects: Vec<Object>,
    work: &'a Workdir,
}

/// Does an object of an earlier build do?
#[derive(Clone, Copy, PartialEq)]
enum Reuse {
    Yes,
    No,
}

/// Separates files to compile from objects and archives for the linker.
pub(super) fn split(files: &[PathBuf]) -> (Vec<&Path>, Vec<&Path>) {
    files.iter().map(PathBuf::as_path).partition(|f| {
        let ext = f.extension().and_then(|e| e.to_str()).unwrap_or("");
        matches!(ext, "c" | "m" | "mm" | "cc" | "cpp" | "cxx" | "C")
    })
}

impl<'a> Natives<'a> {
    pub fn build(
        cc: &Toolchain, generated: &'a [String], units: &'a [Unit], files: &[&'a Path], work: &'a Workdir,
    ) -> Result<Self, CompileError> {
        let generated = generated.iter().map(|text| Source::Generated(text));
        let sources: Vec<Source> =
            generated.chain(units.iter().map(Source::Unit)).chain(files.iter().copied().map(Source::File)).collect();
        let objects = compile_all(cc, &sources.iter().collect::<Vec<_>>(), work, Reuse::Yes)?;
        Ok(Self { sources, objects, work })
    }

    pub fn paths(&self) -> impl Iterator<Item = &Path> {
        self.objects.iter().map(Object::path)
    }

    /// Compiles again what came from earlier builds. True if an object of them
    /// was not what the compiler makes.
    pub fn repair(&mut self, cc: &Toolchain) -> bool {
        let found: Vec<usize> = (0..self.objects.len()).filter(|i| matches!(self.objects[*i], Object::Found(_))).collect();
        let content = |object: &Object| std::fs::read(object.path()).ok();
        let before: Vec<_> = found.iter().map(|i| content(&self.objects[*i])).collect();
        let sources: Vec<_> = found.iter().map(|i| &self.sources[*i]).collect();
        // The error of the linker says more than one from here.
        let Ok(objects) = compile_all(cc, &sources, self.work, Reuse::No) else { return false };
        let mut differs = false;
        for ((i, before), object) in found.into_iter().zip(before).zip(objects) {
            differs |= before.is_none() || before != content(&object);
            self.objects[i] = object;
        }
        differs
    }
}

fn compile_all(cc: &Toolchain, sources: &[&Source], work: &Workdir, reuse: Reuse) -> Result<Vec<Object>, CompileError> {
    if sources.is_empty() {
        return Ok(Vec::new());
    }
    let cache = Cache::open(cc);
    // Long texts first, so that none of them starts when the rest is done.
    let mut order: Vec<usize> = (0..sources.len()).collect();
    order.sort_by_key(|i| match sources[*i] {
        Source::Generated(text) => std::cmp::Reverse(text.len()),
        _ => std::cmp::Reverse(0),
    });
    let next = AtomicUsize::new(0);
    let results: Vec<Mutex<Option<Result<Object, CompileError>>>> = sources.iter().map(|_| Mutex::new(None)).collect();
    let jobs = std::thread::available_parallelism().map_or(2, |n| n.get()).min(sources.len());
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            scope.spawn(|| {
                loop {
                    let Some(i) = order.get(next.fetch_add(1, Ordering::Relaxed)) else { break };
                    *results[*i].lock().unwrap() = Some(object(cc, cache.as_ref(), sources[*i], work, reuse));
                }
            });
        }
    });
    results.into_iter().map(|r| r.into_inner().unwrap().expect("every source was built")).collect()
}

fn object(cc: &Toolchain, cache: Option<&Cache>, source: &Source, work: &Workdir, reuse: Reuse) -> Result<Object, CompileError> {
    let path = match source {
        Source::Generated(text) => return generated(cc, cache, text, work, reuse),
        Source::File(path) => *path,
        Source::Unit(unit) => match cache.and_then(|c| c.unit(unit)) {
            Some(path) => return object(cc, cache, &Source::File(&path), work, reuse),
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
    if let Some(object) = entry.lookup().filter(|_| reuse == Reuse::Yes) {
        return Ok(Object::Found(object));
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
fn generated(cc: &Toolchain, cache: Option<&Cache>, text: &str, work: &Workdir, reuse: Reuse) -> Result<Object, CompileError> {
    debug_assert!(deps::stands_alone(text), "the key of the cache says nothing about other files");
    let entry = cache.map(|cache| cache.generated(cc, text));
    if let Some(path) = entry.as_ref().and_then(|entry| entry.lookup()).filter(|_| reuse == Reuse::Yes) {
        return Ok(Object::Found(path));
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
