//! The folder of the cache: files that are checked when they are read, and the
//! removal of old ones.
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom};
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
        close(root, &dir);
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
        let mut file = open(&path)?;
        // The end first: a damaged file may claim to be of any size.
        let end = file.seek(SeekFrom::End(-(SEAL as i64))).ok()?;
        let mut tail = [0; SEAL];
        file.read_exact(&mut tail).ok()?;
        if tail[..16] != seal(name, &[], end)[..16] {
            return None;
        }
        file.rewind().ok()?;
        let mut content = Vec::new();
        file.read_to_end(&mut content).ok()?;
        let end = content.len().checked_sub(SEAL)?;
        if content[end..] != seal(name, &content[..end], end as u64) {
            return None;
        }
        content.truncate(end);
        touch(&path);
        Some(content)
    }

    pub fn put(&self, name: &str, content: &[u8]) -> Option<()> {
        let content = [content, &seal(name, content, content.len() as u64)].concat();
        Staged::private(&self.0, "tmp", &content).ok()?.publish(&self.0.join(name)).ok()
    }

    /// The path of a file with exactly this text.
    pub fn text(&self, name: &str, text: &str) -> Option<PathBuf> {
        let path = self.0.join(name);
        let is_same = |mut file: File| {
            let mut found = Vec::new();
            file.metadata().is_ok_and(|meta| meta.len() == text.len() as u64)
                && file.read_to_end(&mut found).is_ok() && found == text.as_bytes()
        };
        if open(&path).is_some_and(is_same) {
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

fn open(path: &Path) -> Option<File> {
    let file = File::open(path).ok()?;
    let meta = file.metadata().ok()?;
    (meta.is_file() && is_private(&meta)).then_some(file)
}

fn seal(name: &str, content: &[u8], len: u64) -> [u8; SEAL] {
    let mut seal = [0; SEAL];
    seal[..8].copy_from_slice(MARK);
    seal[8..16].copy_from_slice(&len.to_le_bytes());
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

/// Earlier versions left the access rights to the umask, which on many Linux
/// systems lets the group write. Such a cache is closed and starts empty: what
/// lies there may come from anybody. A folder that holds more than our objects
/// is not ours to close.
#[cfg(unix)]
fn close(root: &Path, dir: &Path) {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let is_open = |path: &Path| {
        fs::symlink_metadata(path).is_ok_and(|meta| meta.is_dir() && is_mine(&meta) && meta.mode() & FOREIGN != 0)
    };
    let shut = |path: &Path| fs::set_permissions(path, fs::Permissions::from_mode(0o700)).is_ok();
    let is_only_ours = || {
        fs::read_dir(root).is_ok_and(|files| files.flatten().all(|file| file.path() == *dir))
    };
    let root_was_open = is_open(root) && fs::metadata(root).is_ok_and(|meta| meta.mode() & 0o1000 == 0);
    if root_was_open && !(is_only_ours() && shut(root)) {
        return;
    }
    if (root_was_open || is_open(dir)) && fs::symlink_metadata(dir).is_ok_and(|meta| meta.is_dir()) && shut(dir) {
        let _ = fs::remove_dir_all(dir);
    }
}

#[cfg(not(unix))]
fn close(_: &Path, _: &Path) {}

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
