//! Turns generated code and native files into an executable.
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::diagnostics::CompileError;
use crate::syntax::loader::NativeModules;

use super::native::{self, Natives};
use super::output::{self, Staged, Workdir};
use super::toolchain::{homebrew_openssl, Toolchain};
use super::{embedded, Target};

/// Text for the C compiler driver.
pub enum Generated {
    Assembly(String),
    C(String),
}

impl Generated {
    pub fn uses_runtime(&self) -> bool {
        let (Generated::Assembly(text) | Generated::C(text)) = self;
        text.contains("qed_rt_")
    }
}

pub struct LinkJob<'a> {
    pub entry: &'a Path,
    pub code: &'a Generated,
    pub target: Target,
    pub output: &'a Path,
    pub extra_files: &'a [PathBuf],
    pub link_flags: &'a [String],
    pub emit_asm: Option<&'a Path>,
    pub strip: bool,
    pub debug: bool,
    pub optimize: bool,
    pub modules: NativeModules,
}

pub fn link_binary(job: &LinkJob) -> Result<(), CompileError> {
    output::check_link_paths(job.entry, job.extra_files, job.output, job.emit_asm)?;
    let cc = Toolchain { target: job.target, strip: job.strip, debug: job.debug, optimize: job.optimize };
    build(job, &cc).map_err(|err| {
        match (err.code == "E0502", job.modules) {
            (true, NativeModules { net: true, .. }) if !is_about_openssl(&err) => err.with_hint(curl_hint(job.target)),
            (true, NativeModules { tls: true, .. }) => err.with_hint(openssl_hint(job.target)),
            _ => err,
        }
    })
}

fn build(job: &LinkJob, cc: &Toolchain) -> Result<(), CompileError> {
    // Several builds may export assembly to the same path, so the compiler
    // reads its own copy.
    let work = Workdir::new()?;
    let main = match job.code {
        Generated::Assembly(text) => work.write("main.s", text)?,
        Generated::C(text) => {
            let source = work.write("main.c", text)?;
            if job.emit_asm.is_some() { compile(cc, &source, "-S", work.file("main.s"))? } else { source }
        }
    };
    if let Some(path) = job.emit_asm {
        let text = std::fs::read(&main)
            .map_err(|e| CompileError::new("E0500", path.display().to_string(), e.to_string()))?;
        let dir = path.parent().unwrap_or(Path::new("."));
        Staged::new(dir, "s", &text)?.publish(path)?;
    }

    let dir = job.output.parent().unwrap_or(Path::new("."));
    let ext = if job.target == Target::X86_64Windows { "exe" } else { "bin" };
    let binary = Staged::new(dir, ext, &[])?;
    let mut modules = job.modules;
    modules.foreign |= !job.extra_files.is_empty() || !job.link_flags.is_empty();
    let units = embedded::units(modules, job.code.uses_runtime());
    let (sources, inputs) = native::split(job.extra_files);

    if units.is_empty() && sources.is_empty() && !cc.debug {
        // One driver call compiles and links.
        let mut cmd = cc.command();
        add_main(&mut cmd, cc, &main);
        cmd.args(inputs);
        finish(cmd, job, cc, binary)?;
        return Ok(());
    }

    let (object, natives) = std::thread::scope(|scope| {
        let natives = scope.spawn(|| Natives::build(cc, &units, &sources));
        let object = compile(cc, &main, "-c", work.file("main.o"));
        (object, natives.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    });
    let (object, natives) = (object?, natives?);
    let mut cmd = cc.command();
    cmd.arg(object);
    cmd.args(natives.paths());
    cmd.args(inputs);
    finish(cmd, job, cc, binary)?;
    if cc.debug && job.target == Target::Arm64Macos {
        // The debug data stays in the object files, which go away with us.
        let mut cmd = Command::new("dsymutil");
        cmd.arg(job.output).arg("-o").arg(debug_bundle(job.output));
        cc.run(cmd)?;
    }
    Ok(())
}

/// Where macOS keeps the debug data of a program.
pub(crate) fn debug_bundle(binary: &Path) -> PathBuf {
    let mut path = binary.as_os_str().to_owned();
    path.push(".dSYM");
    path.into()
}

fn add_main(cmd: &mut Command, cc: &Toolchain, main: &Path) {
    if main.extension().is_some_and(|e| e == "c") {
        cmd.args(cc.generated_flags());
    }
    cmd.arg(main);
}

fn compile(cc: &Toolchain, main: &Path, mode: &str, out: PathBuf) -> Result<PathBuf, CompileError> {
    let mut cmd = cc.command();
    add_main(&mut cmd, cc, main);
    cmd.arg(mode).arg("-o").arg(&out);
    cc.run(cmd)?;
    Ok(out)
}

fn finish(mut cmd: Command, job: &LinkJob, cc: &Toolchain, binary: Staged) -> Result<(), CompileError> {
    cmd.args(cc.strip_flags()).arg("-o").arg(binary.path());
    // On Linux, library flags must follow the objects that need them.
    cmd.args(job.link_flags);
    if job.modules.net && !job.link_flags.iter().any(|f| f == "-lcurl") {
        cmd.arg("-lcurl");
    }
    if job.modules.tls {
        if job.target == Target::Arm64Macos {
            if let Some(openssl) = homebrew_openssl() {
                cmd.arg(format!("-L{}", openssl.lib));
            }
        }
        cmd.args(["-lssl", "-lcrypto"]);
    }
    if job.modules.tcp && job.target == Target::X86_64Windows {
        cmd.arg("-lws2_32");
    }
    if (job.modules.thread || job.modules.tcp) && job.target != Target::X86_64Windows {
        cmd.arg("-pthread");
    }
    cc.run(cmd)?;
    binary.publish(job.output)
}

fn curl_hint(target: Target) -> &'static str {
    match target {
        Target::Arm64Macos => "std/net needs libcurl development headers and library from the macOS SDK/Xcode Command Line Tools (curl.h + libcurl); install them and retry",
        Target::X86_64Linux => "std/net needs libcurl development headers and library; install libcurl4-openssl-dev (Debian/Ubuntu) or libcurl-devel (Fedora) and retry",
        Target::X86_64Windows => "std/net needs MinGW-w64 libcurl headers and library (curl/curl.h + libcurl) available to gcc; install the matching MinGW libcurl package and retry",
    }
}

fn is_about_openssl(err: &CompileError) -> bool {
    ["OpenSSL", "openssl", "-lssl", "-lcrypto", "SSL_"].iter().any(|word| err.message.contains(word))
}

fn openssl_hint(target: Target) -> &'static str {
    match target {
        Target::Arm64Macos => "std/tls needs OpenSSL 3 or later from Homebrew, because macOS has no headers for its own TLS library: run `brew install openssl` and retry",
        Target::X86_64Linux => "std/tls needs the headers and library of OpenSSL 3 or later; install libssl-dev (Debian/Ubuntu) or openssl-devel (Fedora) and retry",
        Target::X86_64Windows => "std/tls needs MinGW-w64 OpenSSL 3 or later (openssl/ssl.h + libssl) available to gcc; install the matching MinGW openssl package and retry",
    }
}
