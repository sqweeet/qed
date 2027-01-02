//! The system C compiler: its name and flags on each target.
use std::path::Path;
use std::process::{Command, Output};
use std::sync::OnceLock;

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
/// Homebrew: the newest of these that is there. `openssl` is whatever Homebrew
/// has by default.
const HOMEBREW: &str = "/opt/homebrew/opt";
const OPENSSL: &[&str] = &["openssl@4", "openssl@3", "openssl"];

/// Headers and library always come from the same version.
pub(super) struct OpenSsl {
    pub include: String,
    pub lib: String,
}

pub(super) fn homebrew_openssl() -> Option<&'static OpenSsl> {
    static FOUND: OnceLock<Option<OpenSsl>> = OnceLock::new();
    FOUND.get_or_init(|| openssl_in(Path::new(HOMEBREW))).as_ref()
}

/// A package without its headers or its library does not count.
fn openssl_in(root: &Path) -> Option<OpenSsl> {
    OPENSSL.iter().map(|name| root.join(name)).find_map(|dir| {
        let (include, lib) = (dir.join("include"), dir.join("lib"));
        let whole = include.join("openssl/ssl.h").is_file() && ["libssl.dylib", "libssl.a"].iter().any(|file| lib.join(file).is_file());
        whole.then(|| OpenSsl { include: include.display().to_string(), lib: lib.display().to_string() })
    })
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
        Self::name(self.target)
    }

    pub fn name(target: Target) -> &'static str {
        match target {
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
            // The compiler looks there last.
            if let Some(openssl) = homebrew_openssl() {
                flags.extend(["-idirafter", openssl.include.as_str()]);
            }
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn openssl_is_the_newest_whole_one() {
        let root = std::env::temp_dir().join(format!("qed_openssl_{}", std::process::id()));
        let add = |name: &str, file: &str| {
            let path = root.join(name).join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "").unwrap();
        };
        let found = || openssl_in(&root).map(|o| {
            let version = |path: &str| Path::new(path).parent().unwrap().file_name().unwrap().to_str().unwrap().to_string();
            assert_eq!(version(&o.include), version(&o.lib));
            version(&o.lib)
        });
        assert_eq!(found(), None);
        add("openssl", "include/openssl/ssl.h");
        assert_eq!(found(), None);
        add("openssl", "lib/libssl.dylib");
        assert_eq!(found().as_deref(), Some("openssl"));
        add("openssl@3", "include/openssl/ssl.h");
        add("openssl@3", "lib/libssl.a");
        assert_eq!(found().as_deref(), Some("openssl@3"));
        // Only a library: its headers would come from another version.
        add("openssl@4", "lib/libssl.dylib");
        assert_eq!(found().as_deref(), Some("openssl@3"));
        add("openssl@4", "include/openssl/ssl.h");
        assert_eq!(found().as_deref(), Some("openssl@4"));
        fs::remove_dir_all(&root).unwrap();
    }
}
