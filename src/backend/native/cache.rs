//! Object cache in the user's cache directory.
//!
//! A manifest, named by compiler, flags and source path, lists every file the
//! object was built from. The object is named by the manifest plus the state
//! of those files, so a changed file leads to another name and an old object
//! is never picked up. Anything the manifest cannot describe is not cached.
//!
//! Generated C includes nothing: its text, the compiler and the flags name the
//! object directly.
use std::path::{Path, PathBuf};
use std::thread::JoinHandle;
use std::time::SystemTime;

use super::super::embedded::Unit;
use super::super::toolchain::Toolchain;
use super::super::workdir;
use super::compiler::Compiler;
use super::deps;
use super::hash::Hash;
use super::in_parallel;
use super::inputs::{self, Inputs};
use super::store::Store;

/// Part of every name. Change it with the meaning or the form of the files.
const FORMAT: &[u8] = b"3";

pub(super) struct Cache {
    store: Store,
    compiler: Compiler,
}

/// The object of a C file.
pub(super) struct Entry<'a> {
    cache: &'a Cache,
    key: String,
    /// The file if it is a text of the compiler itself.
    own: Option<&'a Path>,
}

/// What is known of the inputs when the compiler starts.
pub(super) enum Before {
    Seen(Inputs),
    /// Text of the compiler itself reads files of the system only. Their age
    /// tells afterwards that they were the same, without a call that lists them.
    /// Not on Windows, where a new file can carry the times of the old one.
    Since(SystemTime),
}

/// Files for the cache, with their names.
pub(super) struct Finished(Vec<(String, Vec<u8>)>);

/// The object of a generated text.
pub(super) struct Text<'a> {
    cache: &'a Cache,
    name: String,
}

/// `QED_CACHE_DIR`, or the platform's directory for data that may be deleted.
fn directory() -> Option<PathBuf> {
    let var = |name: &str| std::env::var_os(name).filter(|v| !v.is_empty()).map(PathBuf::from);
    if let Some(dir) = var("QED_CACHE_DIR") {
        return Some(dir);
    }
    if cfg!(windows) {
        return Some(var("LOCALAPPDATA")?.join("qed").join("cache"));
    }
    if cfg!(target_os = "macos") {
        return Some(var("HOME")?.join("Library/Caches/qed"));
    }
    Some(var("XDG_CACHE_HOME").or_else(|| Some(var("HOME")?.join(".cache")))?.join("qed"))
}

impl Cache {
    pub fn open(compiler: Option<Compiler>) -> Option<Self> {
        let store = Store::open(&directory()?)?;
        let mut compiler = compiler?;
        compiler.key.add(FORMAT);
        Some(Self { store, compiler })
    }

    fn key(&self, flags: Vec<&str>) -> Hash {
        let mut hash = self.compiler.key.clone();
        flags.iter().for_each(|flag| hash.add(flag.as_bytes()));
        hash
    }

    pub fn file(&self, cc: &Toolchain, source: &Path) -> Entry<'_> {
        let mut hash = self.key(cc.native_flags());
        // `__FILE__` and debug data hold the path as it was given.
        hash.add(source.as_os_str().as_encoded_bytes());
        let absolute = std::path::absolute(source).unwrap_or_else(|_| source.to_path_buf());
        hash.add(absolute.as_os_str().as_encoded_bytes());
        Entry { cache: self, key: hash.hex(), own: None }
    }

    /// C inside qedc: the text stands in for the path, which is another one
    /// in each build.
    pub fn unit<'a>(&'a self, cc: &Toolchain, unit: &Unit, path: &'a Path) -> Entry<'a> {
        let mut hash = self.key(cc.native_flags());
        hash.add(unit.name.as_bytes());
        hash.add(unit.source.as_bytes());
        Entry { cache: self, key: hash.hex(), own: Some(path) }
    }

    pub fn generated(&self, cc: &Toolchain, text: &str) -> Text<'_> {
        let mut hash = self.key(cc.common_flags().into_iter().chain(cc.generated_flags()).collect());
        hash.add(text.as_bytes());
        Text { cache: self, name: format!("{}.o", hash.hex()) }
    }

    /// Files the objects of this build, if one compiler has made all of them:
    /// they carry its name from the beginning of the build.
    fn keep(&self, objects: Vec<Finished>, jobs: usize) {
        if !objects.is_empty() && self.compiler.is_unchanged() {
            in_parallel(objects.len(), jobs, |i| {
                // Without it the next build compiles again. The manifest comes
                // last and names an object that is there.
                objects[i].0.iter().all(|(name, content)| self.store.put(name, content).is_some());
            });
        }
    }

    fn headers(&self) -> Option<&str> {
        self.compiler.headers.as_deref()
    }
}

impl Text<'_> {
    pub fn lookup(&self) -> Option<Vec<u8>> {
        self.cache.store.get(&self.name)
    }

    pub fn finish(self, object: &Path) -> Option<Finished> {
        Some(Finished(vec![(self.name, std::fs::read(object).ok()?)]))
    }
}

/// A file name for a generated text.
pub(super) fn name_of(text: &str) -> String {
    let mut hash = Hash::new();
    hash.add(text.as_bytes());
    hash.hex()
}

impl Entry<'_> {
    fn manifest(&self) -> String {
        format!("{}.d", self.key)
    }

    fn object(&self, state: &str) -> String {
        format!("{}-{state}.o", self.key)
    }

    pub fn lookup(&self) -> Option<Vec<u8>> {
        let manifest = String::from_utf8(self.cache.store.get(&self.manifest())?).ok()?;
        self.cache.store.get(&self.object(&inputs::state_of(&manifest, self.cache.headers())?))
    }

    /// Before the compiler reads the files. None if the build cannot be
    /// described exactly.
    pub fn inputs(&self, cc: &Toolchain, source: &Path, rule: &Path) -> Option<Before> {
        if self.own.is_none() {
            // Tells most of the files that cannot be cached, without a compiler.
            deps::includes(source, &String::from_utf8_lossy(&std::fs::read(source).ok()?), false)?;
        } else if cfg!(unix) {
            return Some(Before::Since(SystemTime::now()));
        }
        let mut cmd = std::process::Command::new(cc.program());
        cmd.args(cc.native_flags()).args(["-v", "-M", "-MF"]).arg(rule).arg(source).env("LC_ALL", "C");
        let report = cc.run(cmd).ok()?.stderr;
        self.describe(rule, deps::search_path(&String::from_utf8_lossy(&report))).map(Before::Seen)
    }

    fn describe(&self, rule: &Path, search: Option<Vec<PathBuf>>) -> Option<Inputs> {
        let files = deps::parse_rule(&std::fs::read_to_string(rule).ok()?)?;
        inputs::describe(&files, search, self.own, self.cache.headers())
    }

    /// None unless the object was made from what the inputs hold: the compiler
    /// has read the same files, and all of them are what they were before.
    pub fn finish(&self, object: &Path, before: Before, rule: &Path) -> Option<Finished> {
        let content = std::fs::read(object).ok()?;
        let search = match &before {
            Before::Seen(before) => before.search.clone(),
            Before::Since(_) => None,
        };
        let inputs = self.describe(rule, search)?;
        let is_same = match before {
            Before::Seen(before) => inputs == before,
            Before::Since(start) => inputs.are_older_than(start),
        };
        is_same.then(|| Finished(vec![(self.object(&inputs.state), content), (self.manifest(), inputs.manifest.into_bytes())]))
    }
}

/// Fills the cache while the build goes on.
pub(super) struct Filing(Option<JoinHandle<()>>);

impl Filing {
    pub const NONE: Self = Self(None);

    pub fn start(cache: Option<Cache>, objects: Vec<Finished>, jobs: usize) -> Self {
        Self(Some(std::thread::spawn(move || {
            if let Some(cache) = &cache {
                cache.keep(objects, jobs);
            }
            clean(cache.as_ref());
        })))
    }

    /// Without its files the next build compiles again.
    pub fn finish(&mut self) {
        let _ = self.0.take().map(JoinHandle::join);
    }
}

impl Drop for Filing {
    fn drop(&mut self) {
        self.finish();
    }
}

/// Removes old objects and what killed builds have left, now and then.
fn clean(cache: Option<&Cache>) {
    if let Some(cache) = cache {
        if !cache.store.is_due() {
            return;
        }
        cache.store.evict();
    }
    workdir::sweep();
}
