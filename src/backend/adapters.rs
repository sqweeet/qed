// Embed native standard library code in qedc. Only materialize translation
// units selected by standard module resolution at the final link step.
use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::diagnostics::CompileError;
use crate::syntax::loader::NativeModules;

static NEXT_SOURCE: AtomicUsize = AtomicUsize::new(0);

pub(super) struct Adapter(PathBuf);

impl Adapter {
    fn create(name: &str, source: &str) -> io::Result<Self> {
        let pid = std::process::id();
        for _ in 0..1024 {
            let id = NEXT_SOURCE.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("qed_{name}_adapter_{pid}_{id}.c"));
            match OpenOptions::new().write(true).create_new(true).open(&path) {
                Ok(mut file) => {
                    let adapter = Self(path);
                    let written = file.write_all(source.as_bytes());
                    drop(file);
                    written?;
                    return Ok(adapter);
                }
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(err) => return Err(err),
            }
        }
        Err(io::Error::new(io::ErrorKind::AlreadyExists, "no unique temporary filename"))
    }
}

impl AsRef<std::ffi::OsStr> for Adapter {
    fn as_ref(&self) -> &std::ffi::OsStr {
        self.0.as_os_str()
    }
}

impl Drop for Adapter {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

pub(super) fn sources(modules: NativeModules) -> Result<Vec<Adapter>, CompileError> {
    let mut files = Vec::new();
    for (enabled, name, source) in [
        (modules.net, "net", include_str!("net_adapter.c")),
        (modules.fs, "fs", include_str!("fs_adapter.c")),
        (modules.time, "time", include_str!("time_adapter.c")),
        (modules.random, "random", include_str!("random_adapter.c")),
        (modules.str, "str", include_str!("str_adapter.c")),
        (modules.fmt, "fmt", include_str!("fmt_adapter.c")),
        (modules.os, "os", include_str!("os_adapter.c")),
    ] {
        if enabled {
            files.push(Adapter::create(name, source).map_err(|err| {
                CompileError::new("E0500", format!("std/{name}"),
                    format!("failed to create temporary C source: {err}"))
            })?);
        }
    }
    Ok(files)
}
