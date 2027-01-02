//! Object cache in the user's cache directory.
//!
//! A manifest, named by compiler, flags and source path, lists every file the
//! object was built from. The object is named by the manifest plus the state
//! of those files, so a changed file leads to another name and an old object
//! is never picked up. Anything the manifest cannot describe is not cached.
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

use super::super::embedded::Unit;
use super::super::toolchain::Toolchain;
use super::deps;
use super::hash::Hash;
use super::inputs::{self, stamp, Inputs};
use super::store::Store;

/// Part of every name. Change it with the meaning or the form of the files.
const FORMAT: &[u8] = b"1";

/// Variables that add search paths or options behind our back.
const UNTRACKED: &[&str] = &[
    "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH", "OBJCPLUS_INCLUDE_PATH",
    "COMPILER_PATH", "GCC_EXEC_PREFIX", "CCC_OVERRIDE_OPTIONS", "CCC_ADD_ARGS",
];
/// Tools started through Apple's `xcrun`, such as make and python3, set CPATH
/// to this. It is where the compiler looks first anyway.
const DEFAULT_CPATH: &str = "/usr/local/include";
const TRACKED: &[&str] = &["CPATH", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "DEVELOPER_DIR", "TOOLCHAINS", "SOURCE_DATE_EPOCH"];

pub(super) struct Cache {
    store: Store,
    compiler: Hash,
    toolchain: Option<String>,
}

pub(super) struct Entry<'a> {
    cache: &'a Cache,
    key: String,
    /// The file if it is a text of the compiler itself.
    own: Option<&'a Path>,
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
    pub fn open(cc: &Toolchain) -> Option<Self> {
        let changes_paths = |name: &&str| {
            std::env::var_os(name).is_some_and(|v| *name != "CPATH" || v != DEFAULT_CPATH)
        };
        if UNTRACKED.iter().any(|name| changes_paths(&name)) {
            return None;
        }
        // Not `canonicalize`: on Windows it returns `\\?\C:\...`, and gcc takes
        // the question mark for a file name pattern.
        let store = Store::open(&std::path::absolute(directory()?).ok()?)?;
        let mut compiler = Hash::new();
        compiler.add(FORMAT);
        compiler.add(env!("CARGO_PKG_VERSION").as_bytes());
        // `clang` may be a front that picks a toolchain; the version text
        // names what it picked, the file catches a rebuild of the same version.
        let version = std::process::Command::new(cc.program()).arg("--version").output().ok()?;
        if !version.status.success() {
            return None;
        }
        compiler.add(&version.stdout);
        let program = find_program(cc.program())?;
        // Either adds options and search paths that we do not see.
        if String::from_utf8_lossy(&version.stdout).contains("Configuration file: ") || is_script(&program) {
            return None;
        }
        compiler.add(&stamp(&program)?);
        for name in TRACKED {
            compiler.add(std::env::var_os(name).unwrap_or_default().as_encoded_bytes());
        }
        let toolchain = if cfg!(windows) { deps::windows_toolchain(&program) } else { None };
        Some(Self { store, compiler, toolchain })
    }

    /// Keeps embedded C under a fixed path, so its objects can be cached too.
    pub fn unit(&self, unit: &Unit) -> Option<PathBuf> {
        let mut hash = Hash::new();
        hash.add(unit.source.as_bytes());
        self.store.text(&format!("{}-{}.c", unit.name, hash.hex()), unit.source)
    }

    pub fn entry<'a>(&'a self, cc: &Toolchain, source: &Path, own: Option<&'a Path>) -> Entry<'a> {
        let mut hash = self.compiler.clone();
        for flag in cc.native_flags() {
            hash.add(flag.as_bytes());
        }
        // `__FILE__` and debug data hold the path as it was given.
        hash.add(source.as_os_str().as_encoded_bytes());
        let absolute = std::path::absolute(source).unwrap_or_else(|_| source.to_path_buf());
        hash.add(absolute.as_os_str().as_encoded_bytes());
        Entry { cache: self, key: hash.hex(), own }
    }

    fn headers(&self) -> Option<&str> {
        self.toolchain.as_deref()
    }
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
    pub fn inputs(&self, cc: &Toolchain, source: &Path, rule: &Path) -> Option<Inputs> {
        // Tells most of the files that cannot be cached, without a compiler.
        if self.own.is_none() {
            deps::includes(source, &String::from_utf8_lossy(&fs::read(source).ok()?), false)?;
        }
        let mut cmd = std::process::Command::new(cc.program());
        cmd.args(cc.native_flags()).args(["-v", "-M", "-MF"]).arg(rule).arg(source).env("LC_ALL", "C");
        let report = cc.run(cmd).ok()?.stderr;
        self.describe(rule, deps::search_path(&String::from_utf8_lossy(&report)))
    }

    fn describe(&self, rule: &Path, search: Option<Vec<PathBuf>>) -> Option<Inputs> {
        let files = deps::parse_rule(&fs::read_to_string(rule).ok()?)?;
        inputs::describe(&files, search, self.own, self.cache.headers())
    }

    /// Keeps the object if it was made from what the inputs hold: the compiler
    /// has read the same files, and all of them are what they were before.
    pub fn store(&self, object: &Path, before: &Inputs, rule: &Path) -> Option<()> {
        let content = fs::read(object).ok()?;
        if self.describe(rule, before.search.clone())? != *before {
            return None;
        }
        self.cache.store.put(&self.object(&before.state), &content)?;
        self.cache.store.put(&self.manifest(), before.manifest.as_bytes())?;
        self.cache.store.evict();
        Some(())
    }
}

/// The file that `Command` starts. Windows adds `.exe` to the name and passes
/// over a file without it; it looks next to qedc first.
fn find_program(name: &str) -> Option<PathBuf> {
    let own = if cfg!(windows) { std::env::current_exe().ok().and_then(|exe| exe.parent().map(Path::to_path_buf)) } else { None };
    let file = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    own.into_iter()
        .chain(std::env::split_paths(&std::env::var_os("PATH")?))
        .map(|dir| dir.join(&file))
        .find(|path| is_program(path))
}

fn is_program(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|meta| {
        #[cfg(unix)]
        let can_run = std::os::unix::fs::PermissionsExt::mode(&meta.permissions()) & 0o111 != 0;
        #[cfg(not(unix))]
        let can_run = true;
        meta.is_file() && can_run
    })
}

/// A script may take its options from anywhere.
fn is_script(program: &Path) -> bool {
    let mut start = [0; 2];
    fs::File::open(program).and_then(|mut file| file.read_exact(&mut start)).is_ok() && start == *b"#!"
}
