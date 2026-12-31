//! The system C compiler: its name and flags on each target.
use std::process::{Command, Output};

use crate::diagnostics::CompileError;

use super::Target;

/// Semantics that ISO C leaves open or lets the optimizer exploit. All of
/// them exist in both gcc and clang.
const C_SEMANTICS: &[&str] = &[
    "-std=gnu11",
    "-w",
    // Integers and pointers wrap.
    "-fwrapv",
    "-fno-strict-overflow",
    // A raw pointer may view memory as any type: such accesses have types of
    // their own (`may_alias`, see `c/alias.rs`).
    "-fstrict-aliasing",
    // No fused multiply-add: results equal the assembly backends.
    "-ffp-contract=off",
    "-fno-math-errno",
    // A null dereference faults; it does not erase the checks around it.
    "-fno-delete-null-pointer-checks",
];

/// Everywhere but on macOS the compiler may be gcc; clang ignores the flag.
/// gcc 16.2 takes the argument `x < 0 ? 0 : x` of a call for the constant 0
/// (its ipa-bit-cp). Without the whole pass gcc 13 also runs matmul, matobj and
/// stencil 1.6 to 1.8 times faster, and nothing slower.
const GCC: &str = "-fno-ipa-cp";

/// macOS always has clang, whose float casts can saturate like `fcvtzs`.
const CLANG_ONLY: &[&str] = &["-fno-strict-float-cast-overflow", "-DQED_SAT_F2I", "-fbracket-depth=1024"];

/// macOS has no headers for its own TLS library, so std/tls takes OpenSSL from
/// Homebrew. The compiler looks there last and ignores a missing directory.
struct Openssl {
    include: &'static str,
    lib: &'static str,
}

const HOMEBREW_OPENSSL: [Openssl; 2] = [
    Openssl { include: "/opt/homebrew/opt/openssl@3/include", lib: "/opt/homebrew/opt/openssl@3/lib" },
    Openssl { include: "/opt/homebrew/opt/openssl/include", lib: "/opt/homebrew/opt/openssl/lib" },
];

/// One version for the headers and the library. The choice is a part of the
/// flags, and so of the names of cached objects.
fn homebrew_openssl() -> &'static Openssl {
    let [first, ..] = &HOMEBREW_OPENSSL;
    HOMEBREW_OPENSSL.iter().find(|version| std::path::Path::new(version.include).exists()).unwrap_or(first)
}

pub(super) fn homebrew_openssl_lib() -> &'static str {
    homebrew_openssl().lib
}

#[derive(Clone, Copy)]
pub(super) struct Toolchain {
    pub target: Target,
    /// Hide symbols and strip the result (`--safe`).
    pub strip: bool,
    pub debug: bool,
    pub optimize: bool,
}

impl Toolchain {
    pub fn program(&self) -> &'static str {
        match self.target {
            Target::Arm64Macos => "clang",
            Target::X86_64Linux => "cc",
            // MinGW-w64/UCRT gcc: assembles Intel syntax into COFF and links PE64.
            Target::X86_64Windows => "gcc",
        }
    }

    /// Flags for every invocation.
    pub fn common_flags(&self) -> Vec<&'static str> {
        let mut flags = Vec::new();
        if self.target == Target::Arm64Macos {
            flags.extend(["-arch", "arm64"]);
        }
        if self.strip && self.target != Target::X86_64Windows {
            flags.push("-fvisibility=hidden");
        }
        if self.debug {
            flags.push("-g");
        }
        flags
    }

    pub fn command(&self) -> Command {
        let mut c = Command::new(self.program());
        c.args(self.common_flags());
        c
    }

    /// Flags for C that qedc generates.
    pub fn generated_flags(&self) -> Vec<&'static str> {
        let mut flags = vec![if self.optimize { "-O3" } else { "-O0" }];
        flags.extend(C_SEMANTICS);
        if self.target == Target::Arm64Macos {
            flags.extend(CLANG_ONLY);
        } else {
            flags.push(GCC);
        }
        flags
    }

    /// Flags for native files of the user and of the standard library.
    pub fn native_flags(&self) -> Vec<&'static str> {
        let mut flags = self.common_flags();
        flags.extend(["-O2", "-c"]);
        if self.target == Target::Arm64Macos {
            flags.extend(["-idirafter", homebrew_openssl().include]);
        } else {
            flags.push(GCC);
        }
        flags
    }

    pub fn strip_flags(&self) -> &'static [&'static str] {
        match self.target {
            _ if !self.strip => &[],
            Target::Arm64Macos => &["-Wl,-S,-x"],
            _ => &["-s"],
        }
    }

    pub fn run(&self, mut cmd: Command) -> Result<Output, CompileError> {
        let output = cmd.output().map_err(|e| {
            CompileError::new("E0501", "linker", format!("failed to invoke system C compiler/linker: {e}"))
        })?;
        if output.status.success() {
            return Ok(output);
        }
        let stderr = String::from_utf8_lossy(&output.stderr);
        Err(CompileError::new(
            "E0502",
            "linker",
            format!("linker failed for target {}:\n{}", self.target.name(), stderr),
        ))
    }
}
