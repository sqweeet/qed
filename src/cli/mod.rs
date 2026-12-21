pub mod args;
pub mod spec;

use std::env;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::backend::Target;
use crate::diagnostics::CompileError;
use crate::opt::OptConfig;
use crate::protect::ProtectConfig;
use crate::prover::VerifyMode;
use crate::BuildOptions;

use self::args::parse_common_args;

static RUN_BIN_SEQ: AtomicUsize = AtomicUsize::new(0);

pub fn run() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }

    match args[0].as_str() {
        "spec" => print!("{}", spec::QED_LLM_SPEC),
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
    eprintln!("qedc - QED programming language compiler & formal verifier (ARM64 macOS / x86_64 Linux)");
    eprintln!();
    eprintln!("Usage:");
    eprintln!("  qedc verify <file.qed> [--strict] [--json]");
    eprintln!("  qedc build  <file.qed> [extra.c ...] [-o <out>] [--emit-asm <file.s>] [--target <t>] [-l<lib>] [-L<dir>] [-framework <Name>] [--strict] [--safe] [--safe-seed <N>] [--no-opt] [--json]");
    eprintln!("  qedc run    <file.qed> [extra.c ...] [--target <t>] [-l<lib>] [--strict] [--safe] [--no-opt] [--json]");
    eprintln!("  qedc test   <file.qed> [extra.c ...] [--target <t>] [-l<lib>] [--strict] [--safe] [--no-opt] [--json]");
    eprintln!("  qedc asm    <file.qed> [--target <t>] [--strict] [--safe] [--safe-seed <N>] [--no-opt]");
    eprintln!("  qedc spec   (prints compact LLM reference specification)");
}

fn parse_or_exit(args: &[String]) -> args::ParsedArgs {
    match parse_common_args(args) {
        Ok(p) => p,
        Err(msg) => {
            eprintln!("error: {}", msg);
            process::exit(1);
        }
    }
}

fn report_error_and_exit(err: &CompileError, json: bool) -> ! {
    if json {
        println!("{}", err.to_json());
    } else {
        eprintln!("{}", err);
    }
    process::exit(1);
}

fn cmd_verify(args: &[String]) {
    let parsed = parse_or_exit(args);
    let mode = if parsed.strict {
        VerifyMode::Strict
    } else {
        VerifyMode::Hybrid
    };
    match crate::verify_file(&parsed.input, mode, false) {
        Ok(report) => {
            if parsed.json {
                println!("{}", report.to_json());
            } else {
                let name = parsed
                    .input
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("program");
                print!("{}", report.format_text(name));
            }
        }
        Err(e) => report_error_and_exit(&e, parsed.json),
    }
}

fn cmd_asm(args: &[String]) {
    let parsed = parse_or_exit(args);
    let mode = if parsed.strict {
        VerifyMode::Strict
    } else {
        VerifyMode::Hybrid
    };
    let target = parsed.target.unwrap_or_else(Target::host);
    let opt_cfg = OptConfig {
        enabled: !parsed.no_opt,
    };
    let protect_cfg = ProtectConfig {
        enabled: parsed.safe,
        seed: parsed.safe_seed,
    };
    match crate::compile_to_asm_with_opt(&parsed.input, target, mode, false, &opt_cfg, &protect_cfg)
    {
        Ok((asm, _)) => print!("{}", asm),
        Err(e) => report_error_and_exit(&e, parsed.json),
    }
}

fn cmd_build(args: &[String]) {
    let parsed = parse_or_exit(args);
    let out = parsed.output.unwrap_or_else(|| {
        let stem = parsed
            .input
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("a.out");
        PathBuf::from(stem)
    });
    let opts = BuildOptions {
        target: parsed.target,
        verify_mode: Some(if parsed.strict {
            VerifyMode::Strict
        } else {
            VerifyMode::Hybrid
        }),
        test_mode: false,
        opt: OptConfig {
            enabled: !parsed.no_opt,
        },
        protect: ProtectConfig {
            enabled: parsed.safe,
            seed: parsed.safe_seed,
        },
        extra_c_files: parsed.extra_c_files,
        link_flags: parsed.link_flags,
        keep_asm_path: parsed.emit_asm,
    };
    let t0 = Instant::now();
    match crate::compile_to_binary(&parsed.input, &out, &opts) {
        Ok(report) => {
            if parsed.json {
                println!("{}", report.to_json());
            } else {
                let ms = t0.elapsed().as_secs_f64() * 1000.0;
                let tag = if parsed.safe { ", safe" } else { "" };
                eprintln!(
                    "Built {} in {:.1}ms (Q.E.D.: {} proven, {} runtime-checked{})",
                    out.display(),
                    ms,
                    report.proven_count(),
                    report.runtime_count(),
                    tag
                );
            }
        }
        Err(e) => report_error_and_exit(&e, parsed.json),
    }
}

fn cmd_exec(args: &[String], is_test: bool) {
    let parsed = parse_or_exit(args);
    let pid = process::id();
    let seq = RUN_BIN_SEQ.fetch_add(1, Ordering::SeqCst);
    let tmp_bin = env::temp_dir().join(format!("qed_exec_{}_{}", pid, seq));

    let opts = BuildOptions {
        target: parsed.target,
        verify_mode: Some(if parsed.strict {
            VerifyMode::Strict
        } else {
            VerifyMode::Hybrid
        }),
        test_mode: is_test,
        opt: OptConfig {
            enabled: !parsed.no_opt,
        },
        protect: ProtectConfig {
            enabled: parsed.safe,
            seed: parsed.safe_seed,
        },
        extra_c_files: parsed.extra_c_files,
        link_flags: parsed.link_flags,
        keep_asm_path: None,
    };

    let report = match crate::compile_to_binary(&parsed.input, &tmp_bin, &opts) {
        Ok(r) => r,
        Err(e) => report_error_and_exit(&e, parsed.json),
    };

    if is_test && !parsed.json {
        let name = Path::new(&parsed.input)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("test");
        eprintln!(
            "Verified {} ({} proven, {} runtime-checked)",
            name,
            report.proven_count(),
            report.runtime_count()
        );
    }

    let status = Command::new(&tmp_bin).status();
    let _ = std::fs::remove_file(&tmp_bin);

    match status {
        Ok(s) => {
            if parsed.json && s.success() {
                println!("{}", report.to_json());
            }
            process::exit(s.code().unwrap_or(1));
        }
        Err(e) => {
            eprintln!("error: failed to execute compiled binary: {}", e);
            process::exit(1);
        }
    }
}
