//! A private directory for the files of one build, and the removal of those
//! that a killed build has left.
//!
//! A build holds a lock on a file in its directory. The system releases it when
//! the process ends, however it ends, so another build can tell what is in use.
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::time::Duration;

use crate::diagnostics::CompileError;

use super::output::{error, NEXT_FILE};

/// Without a lock (an older qedc, a file system that has none) only the age
/// tells that nobody needs a file.
const UNLOCKED_AGE: Duration = Duration::from_secs(24 * 3600);
const LOCK: &str = "lock";

/// File names inside are fixed: gcc writes the name of its input into the
/// object, and builds should be reproducible.
pub(crate) struct Workdir {
    path: PathBuf,
    lock: Option<File>,
}

impl Workdir {
    pub(crate) fn new() -> Result<Self, CompileError> {
        let pid = std::process::id();
        let temp = std::env::temp_dir();
        for _ in 0..1024 {
            let seq = NEXT_FILE.fetch_add(1, Ordering::Relaxed);
            let path = temp.join(format!(".qed_{pid}_{seq}"));
            match private_dir().create(&path) {
                Ok(()) => return Ok(Self { lock: lock(&path), path }),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(error(&path, e)),
            }
        }
        Err(CompileError::new("E0500", temp.display().to_string(), "cannot reserve a temporary directory"))
    }

    pub(crate) fn file(&self, name: &str) -> PathBuf {
        self.path.join(name)
    }

    pub(super) fn write(&self, name: &str, text: &str) -> Result<PathBuf, CompileError> {
        let path = self.file(name);
        fs::write(&path, text).map_err(|e| error(&path, e))?;
        Ok(path)
    }
}

impl Drop for Workdir {
    fn drop(&mut self) {
        // Windows removes no open file.
        self.lock = None;
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Makes directories that no other user can enter. Windows gives them the
/// access rights of the directory above.
pub(super) fn private_dir() -> fs::DirBuilder {
    #[allow(unused_mut)]
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder
}

/// The file gets its name once it is locked: whoever finds it unlocked knows
/// that its build has ended.
fn lock(dir: &Path) -> Option<File> {
    let early = dir.join("lock.new");
    let file = File::create_new(&early).ok()?;
    if file.try_lock().is_err() || fs::rename(&early, dir.join(LOCK)).is_err() {
        drop(file);
        let _ = fs::remove_file(early);
        return None;
    }
    Some(file)
}

/// Removes what killed builds have left in the directory for temporary files.
pub(super) fn sweep() {
    let Ok(entries) = fs::read_dir(std::env::temp_dir()) else { return };
    for entry in entries.flatten() {
        if !entry.file_name().to_str().is_some_and(is_ours) {
            continue;
        }
        let Ok(meta) = entry.metadata() else { continue };
        let path = entry.path();
        if !is_mine(&meta) {
            continue;
        }
        let is_old = || meta.modified().is_ok_and(|t| t.elapsed().is_ok_and(|age| age > UNLOCKED_AGE));
        if !meta.is_dir() {
            if is_old() {
                let _ = fs::remove_file(path);
            }
            continue;
        }
        let abandoned = match File::open(path.join(LOCK)) {
            // Our lock keeps other builds that clean up away from it.
            Ok(file) => (file.try_lock().is_ok() && is_still(&file, &path.join(LOCK))).then_some(file),
            Err(_) if is_old() => {
                let _ = fs::remove_dir_all(path);
                continue;
            }
            Err(_) => None,
        };
        if abandoned.is_some() {
            if cfg!(windows) {
                drop(abandoned);
            }
            let _ = fs::remove_dir_all(path);
        }
    }
}

/// `.qed_<process>_<number>`, with an ending or without. Older versions also
/// made `qed_exec_<process>_<number>`.
fn is_ours(name: &str) -> bool {
    let Some(rest) = name.strip_prefix(".qed_").or(name.strip_prefix("qed_exec_")) else { return false };
    let Some((process, rest)) = rest.split_once('_') else { return false };
    let number = rest.split('.').next().unwrap_or("");
    [process, number].iter().all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()))
}

/// Another build may have removed the directory after we opened the file, and
/// a third one may have made it again.
#[cfg(unix)]
fn is_still(file: &File, path: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    match (file.metadata(), fs::metadata(path)) {
        (Ok(a), Ok(b)) => (a.dev(), a.ino()) == (b.dev(), b.ino()),
        _ => false,
    }
}

/// Windows keeps the name of an open file, so nobody could make it again.
#[cfg(not(unix))]
fn is_still(_: &File, path: &Path) -> bool {
    path.exists()
}

/// Does the file belong to the user who runs this process?
#[cfg(unix)]
pub(super) fn is_mine(meta: &fs::Metadata) -> bool {
    std::os::unix::fs::MetadataExt::uid(meta) == user()
}

#[cfg(not(unix))]
pub(super) fn is_mine(_: &fs::Metadata) -> bool {
    true
}

#[cfg(unix)]
pub(super) fn user() -> u32 {
    extern "C" {
        fn geteuid() -> u32;
    }
    // SAFETY: takes nothing, cannot fail.
    unsafe { geteuid() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_names_that_qedc_makes_are_swept() {
        for name in [".qed_12_0", ".qed_12_34.o", "qed_exec_1_2", "qed_exec_1_2.exe", "qed_exec_1_2.dSYM"] {
            assert!(is_ours(name), "{name}");
        }
        for name in [".qed_", ".qed_12", ".qed_a_1", ".qed_1_x", "qed_exec_1_", ".qed", "qed_1_2", ".qed_1_2x"] {
            assert!(!is_ours(name), "{name}");
        }
    }
}
