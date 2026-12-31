//! The folder of the cache: files that are checked when they are read, and the
//! removal of old ones.
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Once;
use std::time::{Duration, SystemTime};

use super::super::output::Staged;
use super::hash::checksum;

const MAX_AGE: Duration = Duration::from_secs(30 * 24 * 3600);

/// Ends every file: a mark, the length and the checksum of what is before it.
const MARK: &[u8; 8] = b"qedcache";
const SEAL: usize = MARK.len() + 16;

pub(super) struct Store(PathBuf);

impl Store {
    /// None if there is no folder, or one that another user could have filled.
    pub fn open(root: &Path) -> Option<Self> {
        let dir = root.join("objects");
        private_dir().recursive(true).create(&dir).ok()?;
        if let Err(problem) = check_owner(root, true).and_then(|()| check_owner(&dir, false)) {
            static ONCE: Once = Once::new();
            ONCE.call_once(|| eprintln!("warning: this build does not use the object cache: {problem}"));
            return None;
        }
        Some(Self(dir))
    }

    /// The content of a file. None if it is missing, damaged or not ours.
    pub fn get(&self, name: &str) -> Option<Vec<u8>> {
        let path = self.0.join(name);
        let mut content = read(&path)?;
        let end = content.len().checked_sub(SEAL)?;
        if content[end..] != seal(name, &content[..end]) {
            return None;
        }
        content.truncate(end);
        touch(&path);
        Some(content)
    }

    pub fn put(&self, name: &str, content: &[u8]) -> Option<()> {
        let content = [content, &seal(name, content)].concat();
        Staged::private(&self.0, "tmp", &content).ok()?.publish(&self.0.join(name)).ok()
    }

    /// The path of a file with exactly this text.
    pub fn text(&self, name: &str, text: &str) -> Option<PathBuf> {
        let path = self.0.join(name);
        if read(&path).is_some_and(|found| found == text.as_bytes()) {
            touch(&path);
            return Some(path);
        }
        Staged::private(&self.0, "c", text.as_bytes()).ok()?.publish(&path).ok()?;
        Some(path)
    }

    /// Drops what no build has used for a month.
    pub fn evict(&self) {
        let Ok(files) = fs::read_dir(&self.0) else { return };
        for file in files.flatten() {
            let old = file.metadata().and_then(|m| m.modified()).is_ok_and(|t| t.elapsed().is_ok_and(|age| age > MAX_AGE));
            if old {
                let _ = fs::remove_file(file.path());
            }
        }
    }
}

fn read(path: &Path) -> Option<Vec<u8>> {
    let mut file = File::open(path).ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() || !is_private(&meta) {
        return None;
    }
    let mut content = Vec::new();
    file.read_to_end(&mut content).ok()?;
    Some(content)
}

fn seal(name: &str, content: &[u8]) -> [u8; SEAL] {
    let mut seal = [0; SEAL];
    seal[..8].copy_from_slice(MARK);
    seal[8..16].copy_from_slice(&(content.len() as u64).to_le_bytes());
    seal[16..].copy_from_slice(&checksum(name, content).to_le_bytes());
    seal
}

fn touch(path: &Path) {
    if let Ok(file) = File::options().append(true).open(path) {
        let _ = file.set_modified(SystemTime::now());
    }
}

/// Makes directories that no other user can enter. Windows gives them the
/// access rights of the directory above.
fn private_dir() -> fs::DirBuilder {
    #[allow(unused_mut)]
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder
}

#[cfg(unix)]
const FOREIGN: u32 = 0o022;

/// Whoever can write to the folder decides what our programs do. The folder
/// above it may be a shared one like /tmp, whose sticky bit keeps others from
/// replacing ours.
#[cfg(unix)]
fn check_owner(dir: &Path, may_be_shared: bool) -> Result<(), String> {
    use std::os::unix::fs::MetadataExt;
    let meta = fs::metadata(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mode = meta.mode();
    if !is_mine(&meta) && !(may_be_shared && meta.uid() == 0) {
        return Err(format!("{} belongs to another user. Set QED_CACHE_DIR to a folder of your own", dir.display()));
    }
    if mode & FOREIGN != 0 && !(may_be_shared && mode & 0o1000 != 0) {
        return Err(format!(
            "other users can write to {} (mode {:o}). Delete it, and qedc makes a new one that is only yours",
            dir.display(), mode & 0o7777,
        ));
    }
    Ok(())
}

/// Windows: %LOCALAPPDATA% is closed to other users, and a folder inside takes
/// over its access rights. For another place the rights are up to the user.
#[cfg(not(unix))]
fn check_owner(_: &Path, _: bool) -> Result<(), String> {
    Ok(())
}

/// Asked of the open file, so nobody can exchange it after the question.
#[cfg(unix)]
fn is_private(meta: &fs::Metadata) -> bool {
    is_mine(meta) && std::os::unix::fs::MetadataExt::mode(meta) & FOREIGN == 0
}

#[cfg(not(unix))]
fn is_private(_: &fs::Metadata) -> bool {
    true
}

/// Does the file belong to the user who runs this process?
#[cfg(unix)]
fn is_mine(meta: &fs::Metadata) -> bool {
    std::os::unix::fs::MetadataExt::uid(meta) == user()
}

#[cfg(unix)]
fn user() -> u32 {
    extern "C" {
        fn geteuid() -> u32;
    }
    // SAFETY: takes nothing, cannot fail.
    unsafe { geteuid() }
}
