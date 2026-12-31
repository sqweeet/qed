//! Keep build inputs and the last working executable intact on failure.
use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::diagnostics::CompileError;
use crate::{pkg::ResolvedProject, syntax::loader::Program, BuildOptions};

fn identity(path: &Path) -> PathBuf {
    // A bare filename has an empty parent. Resolve it before canonicalizing
    // so "out" and "./out" both use the same Windows verbatim path prefix
    // even if the output does not exist yet.
    let absolute = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    fs::canonicalize(&absolute).unwrap_or_else(|_| {
        if let (Some(parent), Some(name)) = (absolute.parent(), absolute.file_name()) {
            if let Ok(dir) = fs::canonicalize(parent) {
                return dir.join(name);
            }
        }
        absolute
    })
}

fn distinct(output: &Path, input: &Path) -> Result<(), CompileError> {
    let a = identity(output);
    let b = identity(input);
    let same = a == b;
    #[cfg(windows)]
    let same = same || a.as_os_str().eq_ignore_ascii_case(b.as_os_str());
    #[cfg(unix)]
    let same = same || {
        use std::os::unix::fs::MetadataExt;
        match (output.metadata(), input.metadata()) {
            (Ok(a), Ok(b)) => a.dev() == b.dev() && a.ino() == b.ino(),
            _ => false,
        }
    };
    if same {
        return Err(CompileError::new(
            "E0500", output.display().to_string(),
            format!("output path conflicts with '{}'", input.display()),
        ).with_hint("choose distinct output paths for -o and --emit-asm, separate from the input files"));
    }
    Ok(())
}

pub(crate) fn check_paths(
    program: &Program,
    project: &ResolvedProject,
    binary: &Path,
    opts: &BuildOptions,
) -> Result<(), CompileError> {
    for out in std::iter::once(binary).chain(opts.keep_asm_path.as_deref()) {
        if out.exists() {
            for module in &program.modules {
                distinct(out, &module.path)?;
            }
            for root in project.project_root.iter().chain(project.dep_roots.values()) {
                distinct(out, &root.join("qed.toml"))?;
                distinct(out, &root.join("qed.lock"))?;
            }
        }
    }
    Ok(())
}

pub(super) fn check_link_paths(
    entry: &Path, extra: &[PathBuf], binary: &Path, assembly: Option<&Path>,
) -> Result<(), CompileError> {
    if let Some(asm) = assembly {
        distinct(binary, asm)?;
    }
    for out in std::iter::once(binary).chain(assembly) {
        if out.metadata().is_ok_and(|m| !m.is_file()) {
            return Err(CompileError::new(
                "E0500", out.display().to_string(), "build output must be a regular file",
            ));
        }
        distinct(out, entry)?;
        for src in extra {
            distinct(out, src)?;
        }
    }
    Ok(())
}

static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);

// The linker may truncate or delete its output even if it fails. Stage on
// the destination filesystem so publishing is a single rename.
pub(super) struct Staged(PathBuf);

/// A private directory for one build. File names inside are fixed: gcc writes
/// the name of its input into the object, and builds should be reproducible.
pub(super) struct Workdir(PathBuf);

impl Workdir {
    pub(super) fn new() -> Result<Self, CompileError> {
        let pid = std::process::id();
        let temp = std::env::temp_dir();
        for _ in 0..1024 {
            let seq = NEXT_FILE.fetch_add(1, Ordering::Relaxed);
            let path = temp.join(format!(".qed_{pid}_{seq}"));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(error(&path, e)),
            }
        }
        Err(CompileError::new("E0500", temp.display().to_string(), "cannot reserve a temporary directory"))
    }

    pub(super) fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    pub(super) fn write(&self, name: &str, text: &str) -> Result<PathBuf, CompileError> {
        let path = self.file(name);
        fs::write(&path, text).map_err(|e| error(&path, e))?;
        Ok(path)
    }
}

impl Drop for Workdir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Clone, Copy)]
enum Access {
    Umask,
    Private,
}

#[cfg(unix)]
impl Access {
    fn mode(self) -> u32 {
        match self {
            Access::Umask => 0o666,
            Access::Private => 0o600,
        }
    }
}

impl Staged {
    pub(super) fn new(dir: &Path, ext: &str, data: &[u8]) -> Result<Self, CompileError> {
        Self::with_access(dir, ext, data, Access::Umask)
    }

    /// Only this user can read or write the file.
    pub(super) fn private(dir: &Path, ext: &str, data: &[u8]) -> Result<Self, CompileError> {
        Self::with_access(dir, ext, data, Access::Private)
    }

    #[cfg_attr(not(unix), allow(unused_variables))]
    fn with_access(dir: &Path, ext: &str, data: &[u8], access: Access) -> Result<Self, CompileError> {
        let pid = std::process::id();
        for _ in 0..1024 {
            let seq = NEXT_FILE.fetch_add(1, Ordering::Relaxed);
            let path = dir.join(format!(".qed_{pid}_{seq}.{ext}"));
            let mut options = OpenOptions::new();
            options.write(true).create_new(true);
            #[cfg(unix)]
            std::os::unix::fs::OpenOptionsExt::mode(&mut options, access.mode());
            match options.open(&path) {
                Ok(mut file) => {
                    let staged = Self(path);
                    let result = file.write_all(data);
                    drop(file);
                    result.map_err(|e| error(&staged.0, e))?;
                    return Ok(staged);
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(error(&path, e)),
            }
        }
        Err(CompileError::new("E0500", dir.display().to_string(), "cannot reserve a temporary output file"))
    }

    pub(super) fn path(&self) -> &Path {
        &self.0
    }

    pub(super) fn publish(mut self, path: &Path) -> Result<(), CompileError> {
        fs::rename(&self.0, path).map_err(|e| error(path, e))?;
        self.0.clear();
        Ok(())
    }
}

impl Drop for Staged {
    fn drop(&mut self) {
        if !self.0.as_os_str().is_empty() {
            let _ = fs::remove_file(&self.0);
        }
    }
}

fn error(path: &Path, err: io::Error) -> CompileError {
    CompileError::new("E0500", path.display().to_string(), format!("cannot write build output: {err}"))
}
