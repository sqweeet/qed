//! Turns generated code and native files into an executable.
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::diagnostics::CompileError;
use crate::syntax::loader::NativeModules;

use super::native::{self, Identity, Natives};
use super::output::{self, Staged};
use super::toolchain::{homebrew_openssl, Toolchain};
use super::workdir::Workdir;
use super::{embedded, Target};

/// Text for the C compiler driver.
pub enum Generated {
    Assembly(String),
    C(String),
    /// C texts that become one program.
    Units(Vec<String>),
}

impl Generated {
    pub fn uses_runtime(&self) -> bool {
        let is_used = |text: &String| text.contains("qed_rt_");
        match self {
            Generated::Assembly(text) | Generated::C(text) => is_used(text),
            Generated::Units(texts) => texts.iter().any(is_used),
        }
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
    link_with(job, native::identify(job.target))
}

/// For a build that has asked for the compiler while it did something else.
pub(crate) fn link_with(job: &LinkJob, compiler: Identity) -> Result<(), CompileError> {
    output::check_link_paths(job.entry, job.extra_files, job.output, job.emit_asm)?;
    let cc = Toolchain { target: job.target, strip: job.strip, debug: job.debug, optimize: job.optimize };
    build(job, &cc, compiler).map_err(|err| {
        match (err.code == "E0502", job.modules) {
            (true, NativeModules { net: true, .. }) if !is_about_openssl(&err) => err.with_hint(curl_hint(job.target)),
            (true, NativeModules { tls: true, .. }) => err.with_hint(openssl_hint(job.target)),
            _ => err,
        }
    })
}

fn build(job: &LinkJob, cc: &Toolchain, compiler: Identity) -> Result<(), CompileError> {
    // Several builds may export assembly to the same path, so the compiler
    // reads its own copy.
    let work = Workdir::new()?;
    let main = match job.code {
        Generated::Units(texts) => return build_units(job, cc, compiler, texts, &work),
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

    let binary = staged_binary(job)?;
    let units = adapters(job);
    let (sources, inputs) = native::split(job.extra_files);

    if units.is_empty() && sources.is_empty() && !cc.debug {
        // One driver call compiles and links.
        let mut cmd = cc.command();
        add_main(&mut cmd, cc, &main);
        cmd.args(inputs);
        finish(cmd, job, cc, &binary)?;
        return binary.publish(job.output);
    }

    let (object, natives) = std::thread::scope(|scope| {
        let natives = scope.spawn(|| Natives::build(cc, compiler, &[], &units, &sources, &work));
        let object = compile(cc, &main, "-c", work.file("main.o"));
        (object, natives.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    });
    let (object, mut natives) = (object?, natives?);
    link(job, cc, Some(&object), &mut natives, &inputs, &binary)?;
    binary.publish(job.output)?;
    if cc.debug && job.target == Target::Arm64Macos {
        // The debug data stays in the object files, which go away with us.
        let mut cmd = Command::new("dsymutil");
        cmd.arg(job.output).arg("-o").arg(debug_bundle(job.output));
        cc.run(cmd)?;
    }
    Ok(())
}

/// Every unit has an object of its own, compiled now or in an earlier build.
fn build_units(job: &LinkJob, cc: &Toolchain, compiler: Identity, texts: &[String], work: &Workdir) -> Result<(), CompileError> {
    let binary = staged_binary(job)?;
    let adapters = adapters(job);
    let (files, inputs) = native::split(job.extra_files);
    let mut objects = Natives::build(cc, compiler, texts, &adapters, &files, work)?;
    link(job, cc, None, &mut objects, &inputs, &binary)?;
    binary.publish(job.output)
}

fn adapters(job: &LinkJob) -> Vec<embedded::Unit> {
    let mut modules = job.modules;
    modules.foreign |= !job.extra_files.is_empty() || !job.link_flags.is_empty();
    embedded::units(modules, job.code.uses_runtime())
}

/// The cache checks its objects, but should one be wrong all the same, a failed
/// link is not the end: objects of earlier builds are compiled again, and only
/// a difference is a reason to link once more.
fn link(
    job: &LinkJob, cc: &Toolchain, main: Option<&Path>, natives: &mut Natives, inputs: &[&Path], binary: &Staged,
) -> Result<(), CompileError> {
    let run = |natives: &Natives| {
        let mut cmd = cc.command();
        cmd.args(main).args(natives.paths()).args(inputs);
        finish(cmd, job, cc, binary)
    };
    match run(natives) {
        Err(_) if natives.repair(cc) => run(natives),
        result => result,
    }
}

fn staged_binary(job: &LinkJob) -> Result<Staged, CompileError> {
    let dir = job.output.parent().unwrap_or(Path::new("."));
    Staged::new(dir, if job.target == Target::X86_64Windows { "exe" } else { "bin" }, &[])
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

fn finish(mut cmd: Command, job: &LinkJob, cc: &Toolchain, binary: &Staged) -> Result<(), CompileError> {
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
    if job.target == Target::X86_64Linux {
        // The other systems have these functions in the library of C. It comes
        // last, because every file and library before it may need it.
        cmd.arg("-lm");
    }
    cc.run(cmd).map(drop)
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
