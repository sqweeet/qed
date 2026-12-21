pub mod arm64;
pub mod x86_64;
pub mod x86_64_win;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::diagnostics::CompileError;
use crate::sema::ir::CheckedProgram;

static TMP_ASM_COUNTER: AtomicUsize = AtomicUsize::new(0);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Target {
    Arm64Macos,
    X86_64Linux,
    X86_64Windows,
}

impl Target {
    pub fn host() -> Self {
        #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
        {
            Target::X86_64Linux
        }
        #[cfg(all(target_arch = "x86_64", target_os = "windows"))]
        {
            Target::X86_64Windows
        }
        #[cfg(not(any(
            all(target_arch = "x86_64", target_os = "linux"),
            all(target_arch = "x86_64", target_os = "windows")
        )))]
        {
            Target::Arm64Macos
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "arm64-macos" | "aarch64-macos" | "arm64" => Ok(Target::Arm64Macos),
            "x86_64-linux" | "x64-linux" | "amd64-linux" | "x64" | "x86_64" => {
                Ok(Target::X86_64Linux)
            }
            "x86_64-windows" | "win64" | "windows" | "x64-windows" => {
                Ok(Target::X86_64Windows)
            }
            other => Err(format!(
                "unknown target '{}' (supported: arm64-macos, x86_64-linux, x86_64-windows)",
                other
            )),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Target::Arm64Macos => "arm64-macos",
            Target::X86_64Linux => "x86_64-linux",
            Target::X86_64Windows => "x86_64-windows",
        }
    }
}

pub fn emit_asm(
    program: &CheckedProgram,
    target: Target,
    test_mode: bool,
    opt_enabled: bool,
) -> String {
    match target {
        Target::Arm64Macos => arm64::emit_arm64_macos(program, test_mode, opt_enabled),
        Target::X86_64Linux => x86_64::emit_x86_64_linux(program, test_mode, opt_enabled),
        Target::X86_64Windows => x86_64_win::emit_x86_64_windows(program, test_mode, opt_enabled),
    }
}

pub fn link_binary(
    entry_path: &Path,
    asm: &str,
    target: Target,
    output_bin: &Path,
    extra_c_files: &[PathBuf],
    link_flags: &[String],
    keep_asm_path: Option<&Path>,
    strip: bool,
) -> Result<(), CompileError> {
    let asm_path = match keep_asm_path {
        Some(p) => p.to_path_buf(),
        None => {
            let pid = std::process::id();
            let seq = TMP_ASM_COUNTER.fetch_add(1, Ordering::SeqCst);
            let stem = entry_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("qed_out");
            std::env::temp_dir().join(format!("{}_{}_{}.s", stem, pid, seq))
        }
    };

    fs::write(&asm_path, asm).map_err(|e| {
        CompileError::new(
            "E0500",
            asm_path.display().to_string(),
            format!("failed to write assembly file: {}", e),
        )
    })?;

    let mut cmd = match target {
        Target::Arm64Macos => {
            let mut c = Command::new("clang");
            c.arg("-arch").arg("arm64");
            if strip {
                c.arg("-fvisibility=hidden").arg("-Wl,-S,-x");
            }
            c
        }
        Target::X86_64Linux => {
            let mut c = Command::new("cc");
            if strip {
                c.arg("-fvisibility=hidden").arg("-s");
            }
            c
        }
        Target::X86_64Windows => {
            // MinGW-w64/UCRT gcc: assembles Intel-syntax .s into COFF and links PE64 .exe.
            // `-lm` is valid on MinGW-w64 (libm is part of the CRT), so link flags pass through.
            let mut c = Command::new("gcc");
            if strip {
                c.arg("-s");
            }
            c
        }
    };

    cmd.arg(&asm_path);
    for cfile in extra_c_files {
        cmd.arg(cfile);
    }
    cmd.arg("-o").arg(output_bin);
    // On Linux ELF, library flags like `-lm` must appear AFTER object/source files!
    for flag in link_flags {
        cmd.arg(flag);
    }

    let output = cmd.output().map_err(|e| {
        CompileError::new(
            "E0501",
            "linker",
            format!("failed to invoke system C compiler/linker: {}", e),
        )
    })?;

    if keep_asm_path.is_none() {
        let _ = fs::remove_file(&asm_path);
    }

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(CompileError::new(
            "E0502",
            "linker",
            format!("linker failed for target {}:\n{}", target.name(), stderr),
        ));
    }

    Ok(())
}
