//! The files an object is built from: which ones, and what is in them.
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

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
    folders: Vec<Option<SystemTime>>,
    /// Where the compiler looks for headers, if it tells.
    pub search: Option<Vec<PathBuf>>,
}

/// What a replaced or rewritten file cannot keep. `rename` and `cp -p` take the
/// time of a change along; the inode and the time of its last change
/// (`ctime`), which no program can set, tell them apart.
#[derive(PartialEq)]
struct Identity {
    len: u64,
    modified: Option<SystemTime>,
    /// `ctime`. Windows has the time of creation, or of the change if later.
    changed: Option<SystemTime>,
    /// Device and inode on Unix, the time of creation on Windows.
    place: [u64; 2],
}

impl Identity {
    fn of(path: &Path) -> Option<Self> {
        let meta = fs::metadata(path).ok()?;
        #[cfg(unix)]
        let (changed, place) = (changed(&meta), {
            use std::os::unix::fs::MetadataExt;
            [meta.dev(), meta.ino()]
        });
        #[cfg(not(unix))]
        let (changed, place) = {
            let created = meta.created().ok();
            let since = created.and_then(|time| time.duration_since(UNIX_EPOCH).ok()).unwrap_or_default();
            (created.max(meta.modified().ok()), [since.as_secs(), since.subsec_nanos().into()])
        };
        Some(Self { len: meta.len(), modified: meta.modified().ok(), changed, place })
    }
}

impl Inputs {
    /// Was everything here before `start`? For files of the system that says
    /// as much as a look at them at that time.
    pub fn are_older_than(&self, start: SystemTime) -> bool {
        // Some file systems and kernels round the time of a change down.
        let is_old = |time: SystemTime| start.duration_since(time).is_ok_and(|age| age > Duration::from_secs(3));
        self.identities.iter().all(|file| file.changed.is_some_and(is_old)) && self.folders.iter().flatten().copied().all(is_old)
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
fn renamed(dir: &Path) -> Option<SystemTime> {
    let meta = fs::metadata(dir).ok()?;
    let changed = changed(&meta)?;
    (Some(changed) != meta.modified().ok()).then_some(changed)
}

#[cfg(unix)]
fn changed(meta: &fs::Metadata) -> Option<SystemTime> {
    use std::os::unix::fs::MetadataExt;
    let since = Duration::new(meta.ctime().try_into().ok()?, meta.ctime_nsec().try_into().ok()?);
    UNIX_EPOCH.checked_add(since)
}

/// Windows keeps no such time.
#[cfg(not(unix))]
fn renamed(_: &Path) -> Option<SystemTime> {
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
    let time = meta.modified().ok()?.duration_since(UNIX_EPOCH).ok()?;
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_file_or_folder_changed_around_the_start_is_not_older() {
        let dir = std::env::temp_dir().join(format!("qed_inputs_{}", std::process::id()));
        fs::create_dir_all(dir.join("inc")).unwrap();
        let header = dir.join("inc/a.h");
        fs::write(&header, "int a;\n").unwrap();
        // The date says nothing: `cp -p` and packages bring old ones along.
        fs::File::options().write(true).open(&header).unwrap().set_modified(UNIX_EPOCH).unwrap();
        let inputs = describe(&[header], None, None, None).unwrap();
        let now = SystemTime::now();
        assert!(!inputs.are_older_than(now));
        assert!(!inputs.are_older_than(now - Duration::from_secs(60)));
        assert!(inputs.are_older_than(now + Duration::from_secs(60)));
        fs::remove_dir_all(&dir).unwrap();
    }
}
