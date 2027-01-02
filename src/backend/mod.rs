pub mod arm64;
pub mod c;
pub mod clayout;
pub mod adapters;
pub(crate) mod embedded;
mod format;
mod frame;
pub mod link;
pub(crate) mod native;
pub(crate) mod output;
mod statics;
mod toolchain;
pub(crate) mod widen;
pub(crate) mod workdir;
pub mod x86_64;
pub mod x86_64_win;

use crate::sema::ir::CheckedProgram;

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

/// Which code generator builds a program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Codegen {
    /// C on the machine's own target, assembly for `--safe` and other targets.
    #[default]
    Auto,
    Asm,
    C,
}

impl Codegen {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "asm" => Ok(Codegen::Asm),
            "c" => Ok(Codegen::C),
            other => Err(format!("unknown backend '{other}' (supported: c, asm)")),
        }
    }

    /// True for C. Hardening lives in the assembly backends, and C for
    /// another target could not be compiled here.
    pub fn uses_c(self, target: Target, safe: bool) -> Result<bool, String> {
        let native = target == Target::host();
        match self {
            Codegen::Asm => Ok(false),
            Codegen::Auto => Ok(native && !safe),
            Codegen::C if safe => Err("--safe needs the assembly backend; drop --backend c".into()),
            Codegen::C if !native => Err(format!(
                "--backend c builds for this machine ({}) only; use --backend asm for {}",
                Target::host().name(), target.name(),
            )),
            Codegen::C => Ok(true),
        }
    }
}

pub fn emit_asm(
    program: &CheckedProgram,
    target: Target,
    test_mode: bool,
    opt_enabled: bool,
) -> String {
    let (mut asm, comment) = match target {
        Target::Arm64Macos => (arm64::emit_arm64_macos(program, test_mode, opt_enabled), "//"),
        Target::X86_64Linux => (x86_64::emit_x86_64_linux(program, test_mode, opt_enabled), "#"),
        Target::X86_64Windows => (x86_64_win::emit_x86_64_windows(program, test_mode, opt_enabled), "#"),
    };
    if asm.contains(format::PRINT) || asm.contains(format::FORMAT) {
        asm.push_str(&format!("\n{comment} Prints through the QED runtime. Link the C file from `qedc runtime` with this one.\n"));
    }
    asm
}

/// Does the program use `attempt` of `std/thread`? Then a failed check asks the
/// runtime what ends: the program or only some work.
fn contains_failures(program: &crate::sema::ir::CheckedProgram) -> bool {
    use crate::prover::walk::{each_expr, each_stmt, own_exprs};
    let mut found = false;
    for func in program.functions.iter().chain(&program.tests) {
        each_stmt(&func.body, &mut |stmt| own_exprs(stmt, &mut |e| each_expr(e, &mut |e| {
            found |= matches!(&e.kind, crate::sema::ir::TExprKind::Call { target_sym, .. } if target_sym.trim_start_matches('_') == "qed_attempt");
        })));
    }
    found
}
