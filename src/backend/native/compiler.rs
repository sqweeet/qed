//! Which compiler makes the objects, and what in the environment changes them.
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::deps;
use super::hash::Hash;
use super::inputs::stamp;

/// Variables that add search paths or options behind our back.
const UNTRACKED: &[&str] = &[
    "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH", "OBJCPLUS_INCLUDE_PATH",
    "COMPILER_PATH", "GCC_EXEC_PREFIX", "CCC_OVERRIDE_OPTIONS", "CCC_ADD_ARGS",
];
/// Tools started through Apple's `xcrun`, such as make and python3, set CPATH
/// to this. It is where the compiler looks first anyway.
const DEFAULT_CPATH: &str = "/usr/local/include";
const TRACKED: &[&str] = &["CPATH", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "DEVELOPER_DIR", "TOOLCHAINS", "SOURCE_DATE_EPOCH"];
/// Change with every shell or command and mean nothing to a compiler.
const NOISE: &[&str] = &["_", "SHLVL", "OLDPWD", "QED_CACHE_DIR"];
/// A program below this size is a front for the real compiler, or a script.
const SMALL: u64 = 1 << 20;

pub(super) struct Compiler {
    /// As it was called, and the file behind it.
    name: &'static str,
    program: PathBuf,
    stamp: Vec<u8>,
    version: Vec<u8>,
    /// Holds everything here that an object depends on.
    pub key: Hash,
    /// Where its headers are, on Windows.
    pub headers: Option<String>,
}

impl Compiler {
    /// None if its objects depend on more than we can see.
    pub fn find(name: &'static str) -> Option<Self> {
        let changes_paths = |variable: &&str| {
            std::env::var_os(variable).is_some_and(|v| *variable != "CPATH" || v != DEFAULT_CPATH)
        };
        if UNTRACKED.iter().any(|name| changes_paths(&name)) {
            return None;
        }
        let program = find_program(name)?;
        // Before the first call: see `is_unchanged`.
        let stamp = stamp(&program)?;
        let mut key = Hash::new();
        key.add(env!("CARGO_PKG_VERSION").as_bytes());
        // `clang` may be a front that picks a toolchain; the version text
        // names what it picked, the file catches a rebuild of the same version.
        let version = version(name)?;
        key.add(&version);
        for line in String::from_utf8_lossy(&version).lines() {
            if let Some(config) = line.strip_prefix("Configuration file: ") {
                let text = fs::read_to_string(config).ok()?;
                if !text.lines().all(is_plain_option) {
                    return None;
                }
                key.add(text.as_bytes());
            }
        }
        for name in TRACKED {
            key.add(std::env::var_os(name).unwrap_or_default().as_encoded_bytes());
        }
        if fs::metadata(&program).ok()?.len() < SMALL {
            let content = fs::read(&program).ok()?;
            key.add(&content);
            if content.starts_with(b"#!") {
                // It may read options from any file and add folders to the
                // search path. Those of Nix never change, and take the rest
                // from the environment.
                if !program.canonicalize().is_ok_and(|path| path.starts_with("/nix/store")) || !environment_is_fixed() {
                    return None;
                }
                add_environment(&mut key);
            }
        } else {
            key.add(&stamp);
        }
        let headers = if cfg!(windows) { deps::windows_toolchain(&program) } else { None };
        Some(Self { name, program, stamp, version, key, headers })
    }

    /// An update during the build, or a front that picks another toolchain,
    /// would file the objects of the new compiler under the old one.
    pub fn is_unchanged(&self) -> bool {
        stamp(&self.program).is_some_and(|now| now == self.stamp) && version(self.name).is_some_and(|now| now == self.version)
    }
}

fn version(program: &str) -> Option<Vec<u8>> {
    let output = Command::new(program).arg("--version").output().ok()?;
    output.status.success().then_some(output.stdout)
}

/// A line of a configuration file of clang that names no other file to read and
/// no folder to search.
fn is_plain_option(line: &str) -> bool {
    const PLAIN: &[&str] = &["--sysroot", "-isysroot", "--target=", "-L", "-l", "-stdlib=", "-rtlib=", "-std=", "-O", "-m", "-D", "/"];
    line.trim_start().starts_with('#') || line.split_whitespace().all(|word| PLAIN.iter().any(|option| word.starts_with(option)))
}

/// Do all options that the scripts of Nix take from the environment lead into
/// its store?
fn environment_is_fixed() -> bool {
    std::env::vars_os()
        .filter(|(name, _)| name.to_string_lossy().starts_with("NIX_CFLAGS"))
        .all(|(_, value)| value.to_str().is_some_and(leads_into_the_store))
}

fn leads_into_the_store(options: &str) -> bool {
    options.split_whitespace().all(|word| match word.find('/') {
        Some(path) => word[path..].starts_with("/nix/store/") && !word.contains("..") && !word.starts_with('@'),
        None => !word.starts_with(['@', '.']) && (!word.starts_with("-I") && word.starts_with('-')),
    })
}

/// A script may pass on options from any variable, as the one of Nix does.
fn add_environment(key: &mut Hash) {
    let mut variables: Vec<_> = std::env::vars_os().filter(|(name, _)| !NOISE.iter().any(|noise| name == noise)).collect();
    variables.sort();
    for (name, value) in variables {
        key.add(name.as_encoded_bytes());
        key.add(value.as_encoded_bytes());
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn options_that_lead_to_other_files_are_told_apart() {
        for line in ["", "# -I/a", "--sysroot=/Library/Developer/SDKs/MacOSX15.sdk", "-isysroot /a -L/b"] {
            assert!(is_plain_option(line), "{line}");
        }
        for line in ["@more.cfg", "-I/a", "-isystem /a", "-include a.h", "-L/a @b"] {
            assert!(!is_plain_option(line), "{line}");
        }
        for options in ["", " -frandom-seed=ab1 -isystem /nix/store/x-dev/include"] {
            assert!(leads_into_the_store(options), "{options}");
        }
        for options in ["-I/home/me/include", "-isystem inc", "-Iinc", "@/nix/store/x/flags", "-I/nix/store/../../tmp"] {
            assert!(!leads_into_the_store(options), "{options}");
        }
    }
}
