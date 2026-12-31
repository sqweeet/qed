//! Object cache in the user's cache directory.
//!
//! A manifest, named by compiler, flags and source path, lists every file the
//! object was built from. The object is named by the manifest plus the state
//! of those files, so a changed file leads to another name and an old object
//! is never picked up. Anything the manifest cannot describe is not cached.
//!
//! Generated C includes nothing: its text, the compiler and the flags name the
//! object directly.
use std::collections::hash_map::DefaultHasher;
use std::fs;
use std::hash::Hasher;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use super::super::embedded::Unit;
use super::super::output::Staged;
use super::super::toolchain::Toolchain;
use super::deps;

/// Variables that add search paths or options behind our back.
const UNTRACKED: &[&str] = &[
    "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH", "OBJCPLUS_INCLUDE_PATH",
    "COMPILER_PATH", "GCC_EXEC_PREFIX", "CCC_OVERRIDE_OPTIONS", "CCC_ADD_ARGS",
];
/// Tools started through Apple's `xcrun`, such as make and python3, set CPATH
/// to this. It is where the compiler looks first anyway.
const DEFAULT_CPATH: &str = "/usr/local/include";
const TRACKED: &[&str] = &["CPATH", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "DEVELOPER_DIR", "TOOLCHAINS", "SOURCE_DATE_EPOCH"];
const MAX_AGE: Duration = Duration::from_secs(30 * 24 * 3600);
/// An edit adds an object, so a day of work can leave thousands of them.
const MAX_FILES: usize = 4000;
/// How often a build looks for old files.
const EVICT_EVERY: Duration = Duration::from_secs(3600);

pub(super) struct Cache {
    dir: PathBuf,
    compiler: Hash,
    toolchain: Option<String>,
}

pub(super) struct Entry<'a> {
    cache: &'a Cache,
    key: String,
}

/// The object of a generated text.
pub(super) struct Text<'a> {
    cache: &'a Cache,
    object: PathBuf,
}

/// Two independently seeded 64-bit hashes.
#[derive(Clone)]
struct Hash(DefaultHasher, DefaultHasher);

impl Hash {
    fn new() -> Self {
        let mut second = DefaultHasher::new();
        second.write(b"qed");
        Self(DefaultHasher::new(), second)
    }

    /// The length separates neighbouring fields.
    fn add(&mut self, bytes: &[u8]) {
        for h in [&mut self.0, &mut self.1] {
            h.write_u64(bytes.len() as u64);
            h.write(bytes);
        }
    }

    fn hex(&self) -> String {
        format!("{:016x}{:016x}", self.0.finish(), self.1.finish())
    }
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
        let dir = directory()?.join("objects");
        fs::create_dir_all(&dir).ok()?;
        // Not `canonicalize`: on Windows it returns `\\?\C:\...`, and gcc takes
        // the question mark for a file name pattern.
        let dir = std::path::absolute(dir).ok()?;
        let mut compiler = Hash::new();
        compiler.add(env!("CARGO_PKG_VERSION").as_bytes());
        // `clang` may be a front that picks a toolchain; the version text
        // names what it picked, the file catches a rebuild of the same version.
        let version = std::process::Command::new(cc.program()).arg("--version").output().ok()?;
        if !version.status.success() {
            return None;
        }
        compiler.add(&version.stdout);
        let program = find_program(cc.program())?;
        compiler.add(&file_stamp(&program)?);
        for name in TRACKED {
            compiler.add(std::env::var_os(name).unwrap_or_default().as_encoded_bytes());
        }
        let toolchain = if cfg!(windows) { deps::windows_toolchain(&program) } else { None };
        Some(Self { dir, compiler, toolchain })
    }

    /// Keeps embedded C under a fixed path, so its objects can be cached too.
    pub fn unit(&self, unit: &Unit) -> Option<PathBuf> {
        let mut hash = Hash::new();
        hash.add(unit.source.as_bytes());
        let path = self.dir.join(format!("{}-{}.c", unit.name, hash.hex()));
        if fs::read(&path).is_ok_and(|text| text == unit.source.as_bytes()) {
            touch(&path);
            return Some(path);
        }
        Staged::new(&self.dir, "c", unit.source.as_bytes()).ok()?.publish(&path).ok()?;
        Some(path)
    }

    pub fn entry(&self, cc: &Toolchain, source: &Path) -> Entry<'_> {
        let mut hash = self.compiler.clone();
        for flag in cc.native_flags() {
            hash.add(flag.as_bytes());
        }
        // `__FILE__` and debug data hold the path as it was given.
        hash.add(source.as_os_str().as_encoded_bytes());
        let absolute = std::path::absolute(source).unwrap_or_else(|_| source.to_path_buf());
        hash.add(absolute.as_os_str().as_encoded_bytes());
        Entry { cache: self, key: hash.hex() }
    }

    pub fn generated(&self, cc: &Toolchain, text: &str) -> Text<'_> {
        let mut hash = self.compiler.clone();
        for flag in cc.common_flags().into_iter().chain(cc.generated_flags()) {
            hash.add(flag.as_bytes());
        }
        hash.add(text.as_bytes());
        Text { cache: self, object: self.dir.join(format!("{}.o", hash.hex())) }
    }

    fn add_file(&self, state: &mut Hash, path: &Path, content: Option<Vec<u8>>) -> Option<()> {
        state.add(path.as_os_str().as_encoded_bytes());
        if deps::is_system(path, self.toolchain.as_deref()) {
            state.add(&file_stamp(path)?);
        } else {
            state.add(&content.or_else(|| fs::read(path).ok())?);
        }
        Some(())
    }

    /// Drops what no build has used for a month, and the oldest files if there
    /// are too many. Other builds may do the same or read a file at this time:
    /// one that is gone was not needed or is compiled again.
    fn evict(&self) {
        let stamp = self.dir.join("evicted");
        let modified = |path: &Path| fs::metadata(path).and_then(|m| m.modified()).ok();
        if modified(&stamp).is_some_and(|t| t.elapsed().is_ok_and(|age| age < EVICT_EVERY)) {
            return;
        }
        let _ = fs::write(&stamp, "");
        let Ok(files) = fs::read_dir(&self.dir) else { return };
        let mut files: Vec<_> = files.flatten().filter_map(|f| Some((f.metadata().ok()?.modified().ok()?, f.path()))).collect();
        files.sort_by(|a, b| b.cmp(a));
        for (i, (time, path)) in files.iter().enumerate() {
            if i >= MAX_FILES || time.elapsed().is_ok_and(|age| age > MAX_AGE) {
                let _ = fs::remove_file(path);
            }
        }
    }
}

impl Text<'_> {
    pub fn lookup(&self) -> Option<PathBuf> {
        if !is_object(&self.object) {
            return None;
        }
        touch(&self.object);
        Some(self.object.clone())
    }

    pub fn store(self, object: &Path) -> Option<PathBuf> {
        let content = fs::read(object).ok()?;
        Staged::new(&self.cache.dir, "o", &content).ok()?.publish(&self.object).ok()?;
        self.cache.evict();
        Some(self.object)
    }
}

/// A file name for a generated text.
pub(super) fn name_of(text: &str) -> String {
    let mut hash = Hash::new();
    hash.add(text.as_bytes());
    hash.hex()
}

impl Entry<'_> {
    fn manifest(&self) -> PathBuf {
        self.cache.dir.join(format!("{}.d", self.key))
    }

    fn object(&self, state: &Hash) -> PathBuf {
        self.cache.dir.join(format!("{}-{}.o", self.key, state.hex()))
    }

    pub fn lookup(&self) -> Option<PathBuf> {
        let manifest = fs::read_to_string(self.manifest()).ok()?;
        let mut state = Hash::new();
        for line in manifest.lines() {
            match line.strip_prefix('!') {
                Some(absent) if Path::new(absent).exists() => return None,
                Some(absent) => state.add(absent.as_bytes()),
                None => self.cache.add_file(&mut state, Path::new(line), None)?,
            }
        }
        let object = self.object(&state);
        if !is_object(&object) {
            return None;
        }
        touch(&object);
        touch(&self.manifest());
        Some(object)
    }

    /// None if the build cannot be described exactly; the object is then used
    /// once and forgotten.
    pub fn store(&self, object: &Path, rule: &Path, started: SystemTime) -> Option<PathBuf> {
        let files = deps::parse_rule(&fs::read_to_string(rule).ok()?)?;
        let mut manifest = String::new();
        let mut absent = Vec::new();
        let mut state = Hash::new();
        for file in &files {
            // A file saved during the build may differ from what was compiled.
            if fs::metadata(file).ok()?.modified().ok()? >= started {
                return None;
            }
            if deps::is_system(file, self.cache.toolchain.as_deref()) {
                absent.extend(deps::local_override(file));
                self.cache.add_file(&mut state, file, None)?;
            } else {
                let content = fs::read(file).ok()?;
                absent.extend(deps::quoted_includes(file, &String::from_utf8_lossy(&content))?);
                self.cache.add_file(&mut state, file, Some(content))?;
            }
            manifest.push_str(line_safe(file)?);
            manifest.push('\n');
        }
        absent.sort();
        absent.dedup();
        for path in &absent {
            let path = line_safe(path)?;
            state.add(path.as_bytes());
            manifest.push('!');
            manifest.push_str(path);
            manifest.push('\n');
        }
        let cached = self.object(&state);
        Staged::new(&self.cache.dir, "o", &fs::read(object).ok()?).ok()?.publish(&cached).ok()?;
        Staged::new(&self.cache.dir, "d", manifest.as_bytes()).ok()?.publish(&self.manifest()).ok()?;
        self.cache.evict();
        Some(cached)
    }
}

/// One line of the manifest: a path that needs no escaping.
fn line_safe(path: &Path) -> Option<&str> {
    path.to_str().filter(|p| !p.contains(['\n', '\r']) && !p.starts_with('!'))
}

fn file_stamp(path: &Path) -> Option<Vec<u8>> {
    let meta = fs::metadata(path).ok()?;
    let time = meta.modified().ok()?.duration_since(UNIX_EPOCH).ok()?;
    Some(format!("{} {}", meta.len(), time.as_nanos()).into_bytes())
}

fn find_program(name: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .flat_map(|dir| [dir.join(name), dir.join(format!("{name}.exe"))])
        .find(|p| p.is_file())
}

/// A crash or a full disk may leave an empty file behind.
fn is_object(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|m| m.is_file() && m.len() > 0)
}

fn touch(path: &Path) {
    if let Ok(file) = fs::File::options().append(true).open(path) {
        let _ = file.set_modified(SystemTime::now());
    }
}
