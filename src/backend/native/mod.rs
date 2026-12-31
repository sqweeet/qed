//! C that is compiled into objects: units of the generated program and native
//! files of the user and of the standard library. They are compiled in parallel
//! and their objects are cached.
mod cache;
mod compiler;
mod deps;
mod hash;
mod inputs;
mod scan;
mod store;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread::JoinHandle;

use crate::diagnostics::CompileError;

use super::embedded::Unit;
use super::toolchain::Toolchain;
use super::workdir::Workdir;
use super::Target;
use cache::{Cache, Filing, Finished};
use compiler::Compiler;

/// The compiler, once it has told its version.
pub(crate) struct Identity(JoinHandle<Option<Compiler>>);

/// Asks the compiler who it is. That takes longer than all the rest of a build
/// without a change does here, so it runs while the program is checked.
pub(crate) fn identify(target: Target) -> Identity {
    Identity(std::thread::spawn(move || Compiler::find(Toolchain::name(target))))
}

enum Source<'a> {
    Generated(&'a str),
    Unit(&'a Unit),
    File(&'a Path),
}

/// Lies in the directory of the build, so no other build can take it away.
struct Object {
    path: PathBuf,
    /// Compiled by an earlier build.
    is_found: bool,
}

pub(super) struct Natives<'a> {
    sources: Vec<Source<'a>>,
    objects: Vec<Object>,
    work: &'a Workdir,
    filing: Filing,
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
        cc: &Toolchain, compiler: Identity, generated: &'a [String], units: &'a [Unit], files: &[&'a Path], work: &'a Workdir,
    ) -> Result<Self, CompileError> {
        let generated = generated.iter().map(|text| Source::Generated(text));
        let sources: Vec<Source> =
            generated.chain(units.iter().map(Source::Unit)).chain(files.iter().copied().map(Source::File)).collect();
        let cache = if sources.is_empty() { None } else { Cache::open(compiler.0.join().ok().flatten()) };
        let (objects, filing) = compile_all(cc, cache, &sources.iter().enumerate().collect::<Vec<_>>(), work, Reuse::Yes)?;
        Ok(Self { sources, objects, work, filing })
    }

    pub fn paths(&self) -> impl Iterator<Item = &Path> {
        self.objects.iter().map(|object| object.path.as_path())
    }

    /// Compiles again what came from earlier builds. True if an object of them
    /// was not what the compiler makes.
    pub fn repair(&mut self, cc: &Toolchain) -> bool {
        self.filing.finish();
        let found: Vec<usize> = (0..self.objects.len()).filter(|i| self.objects[*i].is_found).collect();
        let content = |object: &Object| std::fs::read(&object.path).ok();
        let before: Vec<_> = found.iter().map(|i| content(&self.objects[*i])).collect();
        let sources: Vec<_> = found.iter().map(|i| (*i, &self.sources[*i])).collect();
        let cache = Cache::open(Compiler::find(cc.program()));
        // The error of the linker says more than one from here.
        let Ok((objects, _)) = compile_all(cc, cache, &sources, self.work, Reuse::No) else { return false };
        let mut differs = false;
        for ((i, before), object) in found.into_iter().zip(before).zip(objects) {
            differs |= before.is_none() || before != content(&object);
            self.objects[i] = object;
        }
        differs
    }
}

/// The number of a source names its files.
fn compile_all(
    cc: &Toolchain, cache: Option<Cache>, sources: &[(usize, &Source)], work: &Workdir, reuse: Reuse,
) -> Result<(Vec<Object>, Filing), CompileError> {
    if sources.is_empty() {
        return Ok((Vec::new(), Filing::NONE));
    }
    // Long texts first, so that none of them starts when the rest is done.
    let mut order: Vec<usize> = (0..sources.len()).collect();
    order.sort_by_key(|i| match sources[*i].1 {
        Source::Generated(text) => std::cmp::Reverse(text.len()),
        _ => std::cmp::Reverse(0),
    });
    let results: Vec<Mutex<Option<Result<Object, CompileError>>>> = sources.iter().map(|_| Mutex::new(None)).collect();
    let finished = Mutex::new(Vec::new());
    let jobs = std::thread::available_parallelism().map_or(2, |n| n.get()).min(sources.len());
    in_parallel(sources.len(), jobs, |i| {
        let (number, source) = sources[order[i]];
        let job = Job { cc, cache: cache.as_ref(), work, number, reuse, finished: &finished };
        *results[order[i]].lock().unwrap() = Some(job.object(source));
    });
    let filing = Filing::start(cache, finished.into_inner().unwrap(), jobs);
    let objects: Result<_, _> = results.into_iter().map(|r| r.into_inner().unwrap().expect("every source was built")).collect();
    Ok((objects?, filing))
}

/// Calls `work` for each number below `count`, on so many threads.
fn in_parallel(count: usize, jobs: usize, work: impl Fn(usize) + Sync) {
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..jobs.min(count) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= count {
                    break;
                }
                work(i);
            });
        }
    });
}

/// One source on its way to an object.
struct Job<'a> {
    cc: &'a Toolchain,
    cache: Option<&'a Cache>,
    work: &'a Workdir,
    number: usize,
    reuse: Reuse,
    finished: &'a Mutex<Vec<Finished>>,
}

impl Job<'_> {
    fn file(&self, ending: &str) -> PathBuf {
        self.work.file(&format!("{}.{ending}", self.number))
    }

    fn object(&self, source: &Source) -> Result<Object, CompileError> {
        match source {
            Source::Generated(text) => self.generated(text),
            Source::File(path) => self.native(path, self.cache.map(|cache| cache.file(self.cc, path))),
            Source::Unit(unit) => {
                let path = self.work.write(&format!("{}.c", unit.name), unit.source)?;
                self.native(&path, self.cache.map(|cache| cache.unit(self.cc, unit, &path)))
            }
        }
    }

    /// An object of an earlier build, as a copy of our own.
    fn found(&self, content: Option<Vec<u8>>) -> Option<Object> {
        let path = self.file("o");
        std::fs::write(&path, content?).ok()?;
        Some(Object { path, is_found: true })
    }

    fn native(&self, source: &Path, entry: Option<cache::Entry>) -> Result<Object, CompileError> {
        if self.reuse == Reuse::Yes {
            if let Some(object) = self.found(entry.as_ref().and_then(|entry| entry.lookup())) {
                return Ok(object);
            }
        }
        let rule = self.file("d");
        let known = entry.and_then(|entry| Some((entry.inputs(self.cc, source, &rule)?, entry)));
        let path = self.file("o");
        let mut cmd = std::process::Command::new(self.cc.program());
        cmd.args(self.cc.native_flags());
        if known.is_some() {
            cmd.arg("-MD").arg("-MF").arg(&rule);
        }
        cmd.arg(source).arg("-o").arg(&path);
        self.cc.run(cmd)?;
        if let Some((inputs, entry)) = known {
            self.finished.lock().unwrap().extend(entry.finish(&path, inputs, &rule));
        }
        Ok(Object { path, is_found: false })
    }

    /// Generated text includes no file, so it names its object together with
    /// the compiler and the flags.
    fn generated(&self, text: &str) -> Result<Object, CompileError> {
        debug_assert!(deps::stands_alone(text), "the key of the cache says nothing about other files");
        let entry = self.cache.map(|cache| cache.generated(self.cc, text));
        if self.reuse == Reuse::Yes {
            if let Some(object) = self.found(entry.as_ref().and_then(|entry| entry.lookup())) {
                return Ok(object);
            }
        }
        // gcc writes the name into the object: it has to follow from the text.
        let source = self.work.write(&format!("{}.c", cache::name_of(text)), text)?;
        let path = self.file("o");
        let mut cmd = self.cc.command();
        cmd.args(self.cc.generated_flags()).arg("-c").arg(&source).arg("-o").arg(&path);
        self.cc.run(cmd)?;
        if let Some(entry) = entry {
            self.finished.lock().unwrap().extend(entry.finish(&path));
        }
        Ok(Object { path, is_found: false })
    }
}
