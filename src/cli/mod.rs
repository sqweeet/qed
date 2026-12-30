pub mod args;
pub mod spec;
mod fault;
mod test;

use std::env;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::backend::{Codegen, Target};
use crate::diagnostics::CompileError;
use crate::opt::OptConfig;
use crate::pkg::{self, ProjectManifest};
use crate::protect::ProtectConfig;
use crate::prover::VerifyMode;
use crate::BuildOptions;

use self::args::{parse_common_args, ParsedArgs};

static RUN_BIN_SEQ: AtomicUsize = AtomicUsize::new(0);

struct ResolvedCli {
    input: PathBuf,
    manifest: Option<ProjectManifest>,
    strict: bool,
    safe: bool,
    target: Option<Target>,
    extra_c_files: Vec<PathBuf>,
    link_flags: Vec<String>,
}

// A consumer such as head can legitimately close its input early. Do not
// let the standard print macros turn that event into a compiler panic.
fn stdout(text: &str) {
    stdout_bytes(text.as_bytes());
}

fn stdout_bytes(text: &[u8]) {
    let mut out = io::stdout().lock();
    if let Err(err) = out.write_all(text).and_then(|_| out.flush()) {
        if err.kind() != io::ErrorKind::BrokenPipe {
            let _ = writeln!(io::stderr(), "error: cannot write output: {err}");
            process::exit(1);
        }
    }
}

fn stdout_json(mut text: String) {
    text.push('\n');
    stdout(&text);
}

fn cli_error(message: impl Into<String>, json: bool) -> ! {
    let err = CompileError::new("E0001", "command line", message);
    if json {
        report_error_and_exit(&err, true);
    }
    eprintln!("error: {}", err.message);
    process::exit(1);
}

pub fn run() {
    let raw: Vec<_> = env::args_os().skip(1).collect();
    let args: Vec<String> = raw.iter().map(|arg| {
        arg.to_str().unwrap_or_else(|| {
            let json = raw.iter().take_while(|a| *a != "--").any(|a| a == "--json");
            cli_error("command-line argument is not valid UTF-8", json)
        }).to_owned()
    }).collect();
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }

    match args[0].as_str() {
        "--version" | "-V" => stdout(concat!("qedc ", env!("CARGO_PKG_VERSION"), "\n")),
        "spec" => stdout(spec::QED_LLM_SPEC),
        "runtime" => stdout(crate::backend::embedded::RUNTIME),
        "new" => cmd_new(&args[1..]),
        "init" => cmd_init(&args[1..]),
        "verify" => cmd_verify(&args[1..]),
        "asm" => cmd_asm(&args[1..]),
        "build" => cmd_build(&args[1..]),
        "run" => cmd_exec(&args[1..], false),
        "test" => cmd_exec(&args[1..], true),
        "-h" | "--help" | "help" => print_usage(),
        other => {
            eprintln!("error: unknown command '{}'", other);
            print_usage();
            process::exit(1);
        }
    }
}

fn print_usage() {
    eprintln!("qedc - QED programming language compiler & formal verifier (ARM64 macOS / x86_64 Linux / x86_64 Windows)");
    eprintln!();
    eprintln!("Usage:");
    eprintln!("  qedc --version | -V  (prints compiler version)");
    eprintln!("  qedc new    <name> [--lib]");
    eprintln!("  qedc init   [--lib]");
    eprintln!("  qedc verify [file.qed] [--strict] [--json] [--facts [<file>:]<line>]");
    eprintln!("  qedc build  [file.qed] [extra.c ...] [-o <out>] [--quick] [--emit-asm <file.s>] [--target <t>] [-l<lib>] [-L<dir>] [-framework <Name>] [--strict] [--safe] [--safe-seed <N>] [--no-opt] [--keep-checks] [--backend c|asm] [-g] [--json]");
    eprintln!("  qedc run    [file.qed] [extra.c ...] [--target <t>] [-l<lib>] [--strict] [--safe] [--no-opt] [--keep-checks] [--backend c|asm] [-g] [--json] [-- <program args...>]");
    eprintln!("  qedc test   [file.qed] [extra.c ...] [--target <t>] [-l<lib>] [--strict] [--safe] [--no-opt] [--keep-checks] [--backend c|asm] [-g] [--filter <text>] [--json]");
    eprintln!("  qedc asm    [file.qed] [--target <t>] [--strict] [--safe] [--safe-seed <N>] [--no-opt]");
    eprintln!("  qedc spec   (prints compact LLM reference specification)");
    eprintln!("  qedc runtime  (prints the C file that assembly from `qedc asm` links with)");
    eprintln!();
    eprintln!("When [file.qed] is omitted, qedc automatically discovers qed.toml in the current or parent directory.");
}

fn cmd_new(args: &[String]) {
    let mut name: Option<String> = None;
    let mut is_lib = false;
    for a in args {
        match a.as_str() {
            "--lib" => is_lib = true,
            s if s.starts_with('-') => {
                eprintln!("error: unknown flag '{}' for 'qedc new'", s);
                process::exit(1);
            }
            s => {
                if name.is_none() {
                    name = Some(s.to_string());
                } else {
                    eprintln!("error: unexpected argument '{}' for 'qedc new'", s);
                    process::exit(1);
                }
            }
        }
    }
    let Some(name) = name else {
        eprintln!("error: missing project name (usage: qedc new <name> [--lib])");
        process::exit(1);
    };
    let dir = PathBuf::from(&name);
    let pkg_name = dir
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(&name);
    if let Err(e) = pkg::scaffold_project(&dir, pkg_name, is_lib) {
        report_error_and_exit(&e, false);
    }
    let kind = if is_lib { "library" } else { "application" };
    eprintln!("Created QED {} '{}' in {}/", kind, pkg_name, dir.display());
    if !is_lib {
        eprintln!("  cd {} && qedc run", dir.display());
    }
}

fn cmd_init(args: &[String]) {
    let mut is_lib = false;
    for a in args {
        match a.as_str() {
            "--lib" => is_lib = true,
            s => {
                eprintln!("error: unknown argument '{}' for 'qedc init'", s);
                process::exit(1);
            }
        }
    }
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let pkg_name = cwd
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("qed_app")
        .to_string();
    if let Err(e) = pkg::scaffold_project(&cwd, &pkg_name, is_lib) {
        report_error_and_exit(&e, false);
    }
    let kind = if is_lib { "library" } else { "application" };
    eprintln!("Initialized QED {} '{}' in {}", kind, pkg_name, cwd.display());
}

fn parse_or_exit(args: &[String]) -> ParsedArgs {
    match parse_common_args(args) {
        Ok(p) => p,
        Err(msg) => {
            let json = args.iter().take_while(|a| *a != "--").any(|a| a == "--json");
            cli_error(msg, json)
        }
    }
}

fn resolve_cli_project(parsed: &ParsedArgs) -> ResolvedCli {
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));

    let (input, manifest) = match &parsed.input {
        Some(path) => {
            let abs = if path.is_absolute() {
                path.clone()
            } else {
                cwd.join(path)
            };
            let start = abs.parent().unwrap_or(&cwd);
            let m = pkg::find_manifest_from(start).map(|mp| {
                ProjectManifest::load(&mp).unwrap_or_else(|e| report_error_and_exit(&e, parsed.json))
            });
            (path.clone(), m)
        }
        None => {
            let Some(mpath) = pkg::find_manifest_from(&cwd) else {
                let err = CompileError::new(
                    "E0001", "command line",
                    "missing input .qed file (and no qed.toml found in current or parent directories)",
                ).with_hint("pass <file.qed>, or run `qedc new <name>` / `qedc init`");
                report_error_and_exit(&err, parsed.json);
            };
            let m = ProjectManifest::load(&mpath)
                .unwrap_or_else(|e| report_error_and_exit(&e, parsed.json));
            let entry = m.entry_path();
            (entry, Some(m))
        }
    };

    let mut strict = parsed.strict;
    let mut safe = parsed.safe;
    let mut target = parsed.target;
    let mut extra_c_files = Vec::new();
    let mut link_flags = Vec::new();

    if let Some(ref m) = manifest {
        strict = strict || m.build.strict;
        safe = safe || m.build.safe;
        if target.is_none() {
            target = m.build.target;
        }
        for cf in &m.build.c_files {
            extra_c_files.push(m.root_dir.join(cf));
        }
        link_flags.extend(m.build.to_link_flags());
    }

    extra_c_files.extend(parsed.extra_c_files.iter().cloned());
    link_flags.extend(parsed.link_flags.iter().cloned());

    ResolvedCli {
        input,
        manifest,
        strict,
        safe,
        target,
        extra_c_files,
        link_flags,
    }
}

fn report_error_and_exit(err: &CompileError, json: bool) -> ! {
    if json {
        stdout_json(err.to_json());
    } else {
        eprintln!("{}", err);
    }
    process::exit(1);
}

fn cmd_verify(args: &[String]) {
    let parsed = parse_or_exit(args);
    let resolved = resolve_cli_project(&parsed);
    if let Some((file, line)) = &parsed.facts {
        match crate::known_facts(&resolved.input, file.as_deref(), *line) {
            Ok(facts) if parsed.json => stdout_json(facts_json(&facts)),
            Ok(facts) => stdout(&facts_text(&facts, *line)),
            Err(e) => report_error_and_exit(&e, parsed.json),
        }
        return;
    }
    let mode = if resolved.strict {
        VerifyMode::Strict
    } else {
        VerifyMode::Hybrid
    };
    match crate::verify_file(&resolved.input, mode, false) {
        Ok(report) => {
            if parsed.json {
                stdout_json(report.to_json());
            } else {
                let name = resolved
                    .input
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("program");
                stdout(&report.format_text(name));
            }
        }
        Err(e) => report_error_and_exit(&e, parsed.json),
    }
}

fn facts_text(facts: &[crate::prover::Facts], line: usize) -> String {
    if facts.is_empty() {
        return format!("Line {line} is never reached.\n");
    }
    let mut out = String::new();
    for (function, known) in facts {
        out += &format!("Known in {function} before line {line}:\n");
        if known.is_empty() {
            out += "  nothing about its variables\n";
        }
        known.iter().for_each(|fact| out += &format!("  {fact}\n"));
    }
    out
}

fn facts_json(facts: &[crate::prover::Facts]) -> String {
    let quoted = |text: &String| format!("\"{}\"", crate::diagnostics::escape_json(text));
    let items = facts.iter().map(|(function, known)| {
        let known: Vec<String> = known.iter().map(quoted).collect();
        format!("{{\"function\":{},\"known\":[{}]}}", quoted(function), known.join(","))
    });
    format!("{{\"ok\":true,\"facts\":[{}]}}", items.collect::<Vec<_>>().join(","))
}

fn cmd_asm(args: &[String]) {
    let parsed = parse_or_exit(args);
    if parsed.codegen == Codegen::C || parsed.debug {
        cli_error("qedc asm prints assembly of qedc's own backend; for C use `qedc build --emit-asm`", parsed.json);
    }
    let resolved = resolve_cli_project(&parsed);
    let mode = if resolved.strict {
        VerifyMode::Strict
    } else {
        VerifyMode::Hybrid
    };
    let target = resolved.target.unwrap_or_else(Target::host);
    let opt_cfg = OptConfig {
        enabled: !parsed.no_opt,
    };
    let protect_cfg = ProtectConfig {
        enabled: resolved.safe,
        seed: parsed.safe_seed,
    };
    match crate::compile_to_asm_with_opt(
        &resolved.input,
        target,
        mode,
        false,
        &opt_cfg,
        &protect_cfg,
    ) {
        Ok((asm, _)) => stdout(&asm),
        Err(e) => report_error_and_exit(&e, parsed.json),
    }
}

fn cmd_build(args: &[String]) {
    let parsed = parse_or_exit(args);
    let resolved = resolve_cli_project(&parsed);
    let target = resolved.target.unwrap_or_else(Target::host);
    let out = parsed.output.unwrap_or_else(|| {
        if let Some(ref m) = resolved.manifest {
            if parsed.input.is_none() {
                return m.default_output_bin(target);
            }
        }
        let stem = resolved
            .input
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("a.out");
        let name = if target == Target::X86_64Windows {
            format!("{}.exe", stem)
        } else {
            stem.to_string()
        };
        PathBuf::from(name)
    });
    if let Some(parent) = out.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }
    let opts = BuildOptions {
        target: resolved.target,
        verify_mode: Some(if resolved.strict {
            VerifyMode::Strict
        } else {
            VerifyMode::Hybrid
        }),
        test_mode: false,
        opt: OptConfig {
            enabled: !parsed.no_opt,
        },
        protect: ProtectConfig {
            enabled: resolved.safe,
            seed: parsed.safe_seed,
        },
        extra_c_files: resolved.extra_c_files,
        link_flags: resolved.link_flags,
        keep_asm_path: parsed.emit_asm,
        codegen: parsed.codegen,
        debug: parsed.debug,
        keep_checks: parsed.keep_checks,
        quick: parsed.quick,
    };
    let t0 = Instant::now();
    match crate::compile_to_binary(&resolved.input, &out, &opts) {
        Ok(report) => {
            if parsed.json {
                stdout_json(report.to_json());
            } else {
                let ms = t0.elapsed().as_secs_f64() * 1000.0;
                let tag = if resolved.safe { ", safe" } else { "" };
                eprintln!(
                    "Built {} in {:.1}ms{}: {} proven, {}{} — {}{}",
                    out.display(),
                    ms,
                    tag,
                    report.proven_count(),
                    report.runtime_note(),
                    report.unchecked_note(),
                    report.verdict(),
                    report.library_note()
                );
            }
        }
        Err(e) => report_error_and_exit(&e, parsed.json),
    }
}

fn cmd_exec(args: &[String], is_test: bool) {
    let parsed = parse_or_exit(args);
    let resolved = resolve_cli_project(&parsed);
    let pid = process::id();
    let seq = RUN_BIN_SEQ.fetch_add(1, Ordering::SeqCst);
    let exe_ext = if resolved.target.unwrap_or_else(Target::host) == Target::X86_64Windows {
        ".exe"
    } else {
        ""
    };
    let tmp_bin = env::temp_dir().join(format!("qed_exec_{}_{}{}", pid, seq, exe_ext));

    let opts = BuildOptions {
        target: resolved.target,
        verify_mode: Some(if resolved.strict {
            VerifyMode::Strict
        } else {
            VerifyMode::Hybrid
        }),
        test_mode: is_test,
        opt: OptConfig {
            enabled: !parsed.no_opt,
        },
        protect: ProtectConfig {
            enabled: resolved.safe,
            seed: parsed.safe_seed,
        },
        extra_c_files: resolved.extra_c_files,
        link_flags: resolved.link_flags,
        keep_asm_path: None,
        codegen: parsed.codegen,
        debug: parsed.debug,
        keep_checks: parsed.keep_checks,
        quick: true,
    };

    let report = match crate::compile_to_binary(&resolved.input, &tmp_bin, &opts) {
        Ok(r) => r,
        Err(e) => report_error_and_exit(&e, parsed.json),
    };

    if is_test && !parsed.json {
        let name = Path::new(&resolved.input)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("test");
        eprintln!(
            "Verified {}: {} proven, {}{}{}",
            name,
            report.proven_count(),
            report.runtime_note(),
            report.unchecked_note(),
            report.library_note()
        );
    }

    let tests = is_test.then(|| test::run(&tmp_bin, &parsed.program_args, &report.tests, parsed.filter.as_deref()));
    let status = if is_test { None } else { Some(Command::new(&tmp_bin).args(&parsed.program_args).status()) };
    let _ = fs::remove_file(&tmp_bin);
    if parsed.debug {
        let _ = fs::remove_dir_all(crate::backend::link::debug_bundle(&tmp_bin));
    }

    let failed = |e: io::Error| -> ! {
        eprintln!("error: failed to execute compiled binary: {}", e);
        process::exit(1);
    };
    let code = match (status, tests) {
        (Some(status), _) => {
            let status = status.unwrap_or_else(|e| failed(e));
            let fault = fault::of(status);
            if let Some(fault) = &fault {
                eprintln!("error: the program was {}", fault.text);
            }
            fault.map(|f| f.code).or(status.code()).unwrap_or(1)
        }
        (None, tests) => report_tests(tests.expect("one of them ran").unwrap_or_else(|e| failed(e)), &parsed),
    };
    if parsed.json && code == 0 {
        stdout_json(report.to_json());
    }
    process::exit(code);
}

fn report_tests(outcome: test::Outcome, parsed: &ParsedArgs) -> i32 {
    if let (Some(filter), 0, true) = (&parsed.filter, outcome.passed, outcome.failed.is_empty()) {
        cli_error(format!("no test has '{filter}' in its name"), parsed.json);
    }
    let failed = !outcome.failed.is_empty();
    if failed && parsed.json {
        stdout_json(outcome.failures_to_json());
    } else {
        stdout(&outcome.text());
    }
    failed as i32
}
