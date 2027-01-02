use std::path::PathBuf;

use crate::backend::{Codegen, Target};

pub struct ParsedArgs {
    pub input: Option<PathBuf>,
    pub output: Option<PathBuf>,
    pub emit_asm: Option<PathBuf>,
    pub extra_c_files: Vec<PathBuf>,
    pub link_flags: Vec<String>,
    pub program_args: Vec<String>,
    pub target: Option<Target>,
    pub strict: bool,
    pub json: bool,
    pub safe: bool,
    pub safe_seed: Option<u64>,
    pub no_opt: bool,
    /// Build in parts, as `run` and `test` do.
    pub quick: bool,
    pub codegen: Codegen,
    pub debug: bool,
    /// Keep the runtime checks of proven facts.
    pub keep_checks: bool,
    /// Only run the tests with this text in their names.
    pub filter: Option<String>,
    /// Show what is known at this line, of the entry file if none is named.
    pub facts: Option<(Option<String>, usize)>,
}

pub fn parse_common_args(args: &[String]) -> Result<ParsedArgs, String> {
    let mut input: Option<PathBuf> = None;
    let mut output = None;
    let mut emit_asm = None;
    let mut extra_c_files = Vec::new();
    let mut link_flags = Vec::new();
    let mut program_args = Vec::new();
    let mut target = None;
    let mut strict = false;
    let mut json = false;
    let mut safe = false;
    let mut safe_seed = None;
    let mut no_opt = false;
    let mut quick = false;
    let mut codegen = Codegen::Auto;
    let mut debug = false;
    let mut keep_checks = false;
    let mut filter = None;
    let mut facts = None;

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "--" {
            program_args.extend(args[i + 1..].iter().cloned());
            break;
        }
        match a {
            "--strict" => strict = true,
            "--json" => json = true,
            "--safe" => safe = true,
            "--no-opt" => no_opt = true,
            "--quick" => quick = true,
            "-g" => debug = true,
            "--keep-checks" => keep_checks = true,
            "--filter" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing text after --filter".to_string());
                }
                filter = Some(args[i].clone());
            }
            "--facts" => {
                i += 1;
                let at = args.get(i).ok_or("missing line after --facts (12, or vec.qed:12)")?;
                let (file, line) = match at.rsplit_once(':') {
                    Some((file, line)) => (Some(file.to_string()), line),
                    None => (None, at.as_str()),
                };
                let line = line.parse().map_err(|_| format!("invalid line '{at}' after --facts"))?;
                facts = Some((file, line));
            }
            "--backend" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing backend after --backend (c, asm)".to_string());
                }
                codegen = Codegen::parse(&args[i])?;
            }
            "--target" => {
                i += 1;
                if i >= args.len() {
                    return Err(
                        "missing target after --target (arm64-macos, x86_64-linux, x86_64-windows)"
                            .to_string(),
                    );
                }
                target = Some(Target::parse(&args[i])?);
            }
            "--safe-seed" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing u64 seed after --safe-seed".to_string());
                }
                let seed = args[i]
                    .parse::<u64>()
                    .map_err(|_| format!("invalid u64 seed '{}'", args[i]))?;
                safe = true;
                safe_seed = Some(seed);
            }
            "-o" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing path after -o".to_string());
                }
                output = Some(PathBuf::from(&args[i]));
            }
            "--emit-asm" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing path after --emit-asm".to_string());
                }
                emit_asm = Some(PathBuf::from(&args[i]));
            }
            "-framework" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing framework name after -framework".to_string());
                }
                link_flags.push("-framework".to_string());
                link_flags.push(args[i].clone());
            }
            s if s.starts_with("-l") || s.starts_with("-L") || s.starts_with("-Wl,") => {
                link_flags.push(s.to_string());
            }
            s if s.starts_with('-') => {
                return Err(format!("unknown flag '{}'", s));
            }
            s => {
                if input.is_none() {
                    input = Some(PathBuf::from(s));
                } else {
                    extra_c_files.push(PathBuf::from(s));
                }
            }
        }
        i += 1;
    }

    Ok(ParsedArgs {
        input,
        output,
        emit_asm,
        extra_c_files,
        link_flags,
        program_args,
        target,
        strict,
        json,
        safe,
        safe_seed,
        no_opt,
        quick,
        codegen,
        debug,
        keep_checks,
        filter,
        facts,
    })
}
