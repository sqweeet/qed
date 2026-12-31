//! The files an object is built from: which ones, and what is in them.
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use super::deps;
use super::hash::Hash;

/// The inputs at one moment. Two of them are equal if no file was changed or
/// replaced in between. That needs no comparison with the clock, which on a
/// network drive is the one of the server.
#[derive(PartialEq)]
pub(super) struct Inputs {
    /// One path per line; `!` stands before one that must not exist.
    pub manifest: String,
    pub state: String,
    identities: Vec<Identity>,
    folders: Vec<Option<std::time::SystemTime>>,
    /// Where the compiler looks for headers, if it tells.
    pub search: Option<Vec<PathBuf>>,
}

/// What a replaced or rewritten file cannot keep. `rename` and `cp -p` take the
/// time of a change along; the inode and the time of its last change
/// (`ctime`), which no program can set, tell them apart.
#[derive(PartialEq)]
struct Identity {
    len: u64,
    modified: Option<std::time::SystemTime>,
    /// Device, inode and `ctime` on Unix. Windows has the time of creation.
    more: [i64; 4],
}

impl Identity {
    fn of(path: &Path) -> Option<Self> {
        let meta = fs::metadata(path).ok()?;
        #[cfg(unix)]
        let more = {
            use std::os::unix::fs::MetadataExt;
            [meta.dev() as i64, meta.ino() as i64, meta.ctime(), meta.ctime_nsec()]
        };
        #[cfg(windows)]
        let more = [std::os::windows::fs::MetadataExt::creation_time(&meta) as i64, 0, 0, 0];
        #[cfg(not(any(unix, windows)))]
        let more = [0; 4];
        Some(Self { len: meta.len(), modified: meta.modified().ok(), more })
    }
}

impl Inputs {
    /// `folders` are those that were seen already.
    fn add(
        &mut self, state: &mut Hash, folders: &mut HashSet<PathBuf>, file: &Path, content: Option<Vec<u8>>, toolchain: Option<&str>,
    ) -> Option<()> {
        self.identities.push(Identity::of(file)?);
        for dir in file.ancestors().skip(1).filter(|dir| !dir.as_os_str().is_empty()) {
            if folders.insert(dir.to_path_buf()) {
                self.folders.push(renamed(dir));
            }
        }
        add_file(state, file, content, toolchain)?;
        self.manifest.push_str(line_safe(file)?);
        self.manifest.push('\n');
        Some(())
    }
}

/// When a folder was renamed last, if nothing was put into it since. A folder
/// that is swapped and swapped back during a compile shows it here only: a new
/// file changes both times, a new name just `ctime`.
#[cfg(unix)]
fn renamed(dir: &Path) -> Option<std::time::SystemTime> {
    use std::os::unix::fs::MetadataExt;
    let meta = fs::metadata(dir).ok()?;
    let changed = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::new(meta.ctime().try_into().ok()?, meta.ctime_nsec() as u32);
    (Some(changed) != meta.modified().ok()).then_some(changed)
}

/// Windows keeps no such time.
#[cfg(not(unix))]
fn renamed(_: &Path) -> Option<std::time::SystemTime> {
    None
}

/// None if the text of a file depends on something that cannot be followed.
/// `own` is the text of the compiler itself, whose place says nothing and which
/// looks for nothing that may be missing.
pub(super) fn describe(
    files: &[PathBuf], search: Option<Vec<PathBuf>>, own: Option<&Path>, toolchain: Option<&str>,
) -> Option<Inputs> {
    let mut inputs = Inputs { manifest: String::new(), state: String::new(), identities: Vec::new(), folders: Vec::new(), search };
    let mut state = Hash::new();
    let mut absent = Vec::new();
    let mut texts = HashMap::new();
    let (mut names, mut near, mut asks_once) = (BTreeSet::new(), BTreeSet::new(), false);
    let mut folders = HashSet::new();
    for file in files.iter().filter(|file| Some(file.as_path()) != own) {
        let is_installed = deps::is_system(file, toolchain);
        if is_installed {
            absent.extend(deps::local_override(file));
        }
        let mut content = None;
        if !is_installed || (own.is_none() && deps::is_from_package(file, toolchain)) {
            let text = fs::read(file).ok()?;
            let includes = deps::includes(file, &String::from_utf8_lossy(&text), is_installed)?;
            absent.extend(includes.missing);
            near.extend(includes.near);
            names.extend(includes.names);
            asks_once |= includes.asks_once;
            // Two files with one text: compilers disagree on whether they are
            // the same for `#pragma once`.
            let place = deps::real(file);
            if !text.is_empty() && texts.insert(hash_of(&text), place.clone()).is_some_and(|other| other != place) {
                return None;
            }
            content = (!is_installed).then_some(text);
        }
        inputs.add(&mut state, &mut folders, file, content, toolchain)?;
    }
    // gcc does not list a header that `#pragma once` skips, but whether it is
    // skipped depends on what it is. So all that an include can mean counts.
    if asks_once {
        near.extend(deps::candidates(&names, inputs.search.as_ref()?));
        let listed: HashSet<&PathBuf> = files.iter().collect();
        for file in near.iter().filter(|file| !listed.contains(file) && file.is_file()) {
            let text = fs::read(file).ok()?;
            if texts.get(&hash_of(&text)).is_some_and(|other| *other != deps::real(file)) {
                return None;
            }
            inputs.add(&mut state, &mut folders, file, Some(text), toolchain)?;
        }
    }
    absent.sort();
    absent.dedup();
    for path in &absent {
        let path = line_safe(path)?;
        state.add(path.as_bytes());
        inputs.manifest.push('!');
        inputs.manifest.push_str(path);
        inputs.manifest.push('\n');
    }
    inputs.state = state.hex();
    Some(inputs)
}

fn hash_of(text: &[u8]) -> String {
    let mut hash = Hash::new();
    hash.add(text);
    hash.hex()
}

/// The state of the files that a manifest names, as they are now.
pub(super) fn state_of(manifest: &str, toolchain: Option<&str>) -> Option<String> {
    let mut state = Hash::new();
    for line in manifest.lines() {
        match line.strip_prefix('!') {
            Some(absent) if Path::new(absent).exists() => return None,
            Some(absent) => state.add(absent.as_bytes()),
            None => add_file(&mut state, Path::new(line), None, toolchain)?,
        }
    }
    Some(state.hex())
}

/// A link that becomes a copy leads to another place with the same content.
fn add_file(state: &mut Hash, path: &Path, content: Option<Vec<u8>>, toolchain: Option<&str>) -> Option<()> {
    state.add(path.as_os_str().as_encoded_bytes());
    state.add(deps::real(path).as_os_str().as_encoded_bytes());
    if deps::is_system(path, toolchain) {
        state.add(&stamp(path)?);
    } else {
        state.add(&content.or_else(|| fs::read(path).ok())?);
    }
    Some(())
}

/// One line of the manifest: a path that needs no escaping.
fn line_safe(path: &Path) -> Option<&str> {
    path.to_str().filter(|p| !p.contains(['\n', '\r']) && !p.starts_with('!'))
}

/// Stands for the content of an installed file.
#[cfg(unix)]
pub(super) fn stamp(path: &Path) -> Option<Vec<u8>> {
    use std::os::unix::fs::MetadataExt;
    let meta = fs::metadata(path).ok()?;
    let time = meta.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?;
    Some(format!("{} {} {:?}", meta.len(), time.as_nanos(), (meta.ctime(), meta.ctime_nsec())).into_bytes())
}

/// Windows tells only times that a change can leave as they were: a new file
/// may even take over the time of creation from the one it replaces.
#[cfg(not(unix))]
pub(super) fn stamp(path: &Path) -> Option<Vec<u8>> {
    let mut content = Hash::new();
    content.add(&fs::read(path).ok()?);
    Some(content.hex().into_bytes())
}
