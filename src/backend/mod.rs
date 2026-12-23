pub mod arm64;
pub mod x86_64;
pub mod x86_64_win;

use std::fs;
use std::fs::OpenOptions;
use std::io::Write as IoWrite;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::diagnostics::CompileError;
use crate::sema::ir::{CheckedProgram, TExpr, TExprKind, TFunction, TStmt};
use std::collections::HashMap;

static TMP_ASM_COUNTER: AtomicUsize = AtomicUsize::new(0);
static TMP_NET_ADAPTER_COUNTER: AtomicUsize = AtomicUsize::new(0);
const NET_ADAPTER_SRC: &str = include_str!("net_adapter.c");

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

/// Assigns deterministic frame scratch offsets (relative to the aggregate storage
/// region) for every value-struct literal and value-struct-returning call expression.
pub(crate) fn collect_struct_scratch(
    func: &TFunction,
    layouts: &HashMap<String, crate::sema::ir::StructLayout>,
    start_cursor: usize,
) -> (HashMap<usize, (usize, usize)>, usize) {
    let mut map = HashMap::new();
    let mut cursor = start_cursor;
    fn walk_expr(
        expr: &TExpr,
        layouts: &HashMap<String, crate::sema::ir::StructLayout>,
        map: &mut HashMap<usize, (usize, usize)>,
        cursor: &mut usize,
    ) {
        if matches!(
            &expr.kind,
            TExprKind::NewStruct { .. } | TExprKind::Call { .. }
        ) && expr.ty.is_value_aggregate(layouts)
        {
            let size = expr.ty.size_bytes_with(layouts);
            map.insert(expr as *const TExpr as usize, (*cursor, size));
            *cursor += size;
        }
        match &expr.kind {
            TExprKind::Unary { expr: inner, .. }
            | TExprKind::Cast { expr: inner, .. }
            | TExprKind::BuiltinFree { ptr_expr: inner, .. }
            | TExprKind::SliceLen { slice: inner }
            | TExprKind::SlicePtr { slice: inner }
            | TExprKind::StrLen { expr: inner }
            | TExprKind::NewArray { len: inner, .. }
            | TExprKind::MakeSlice { len: inner, .. } => walk_expr(inner, layouts, map, cursor),
            TExprKind::Binary { lhs, rhs, .. } => {
                walk_expr(lhs, layouts, map, cursor);
                walk_expr(rhs, layouts, map, cursor);
            }
            TExprKind::Call { args, runtime_requires, .. } => {
                for a in args {
                    walk_expr(a, layouts, map, cursor);
                }
                for (r, _) in runtime_requires {
                    walk_expr(r, layouts, map, cursor);
                }
            }
            TExprKind::BuiltinPrint { args, .. } => {
                for a in args {
                    walk_expr(a, layouts, map, cursor);
                }
            }
            TExprKind::IndexLoad { base, index, .. } => {
                walk_expr(base, layouts, map, cursor);
                walk_expr(index, layouts, map, cursor);
            }
            TExprKind::FieldLoad { base, .. } => walk_expr(base, layouts, map, cursor),
            TExprKind::StrBuild { parts, .. } => {
                for p in parts {
                    walk_expr(p, layouts, map, cursor);
                }
            }
            TExprKind::ArrayLit { elems, .. } => {
                for e in elems {
                    walk_expr(e, layouts, map, cursor);
                }
            }
            TExprKind::NewStruct { field_inits, .. } => {
                for (_, _, e) in field_inits {
                    walk_expr(e, layouts, map, cursor);
                }
            }
            _ => {}
        }
    }
    fn walk_stmt(
        stmt: &TStmt,
        layouts: &HashMap<String, crate::sema::ir::StructLayout>,
        map: &mut HashMap<usize, (usize, usize)>,
        cursor: &mut usize,
    ) {
        match stmt {
            TStmt::StoreLocal { value, .. } | TStmt::Expr(value) => {
                walk_expr(value, layouts, map, cursor)
            }
            TStmt::StoreIndex { base, index, value, .. } => {
                walk_expr(base, layouts, map, cursor);
                walk_expr(index, layouts, map, cursor);
                walk_expr(value, layouts, map, cursor);
            }
            TStmt::StoreField { base, value, .. } => {
                walk_expr(base, layouts, map, cursor);
                walk_expr(value, layouts, map, cursor);
            }
            TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => {
                walk_expr(cond, layouts, map, cursor)
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                walk_expr(cond, layouts, map, cursor);
                for s in then_body {
                    walk_stmt(s, layouts, map, cursor);
                }
                if let Some(eb) = else_body {
                    for s in eb {
                        walk_stmt(s, layouts, map, cursor);
                    }
                }
            }
            TStmt::While { cond, invariants, body, .. } => {
                walk_expr(cond, layouts, map, cursor);
                for inv in invariants {
                    walk_expr(&inv.expr, layouts, map, cursor);
                }
                for s in body {
                    walk_stmt(s, layouts, map, cursor);
                }
            }
            TStmt::For { init, cond, step, invariants, body, .. } => {
                if let Some(i) = init {
                    walk_stmt(i, layouts, map, cursor);
                }
                if let Some(c) = cond {
                    walk_expr(c, layouts, map, cursor);
                }
                if let Some(st) = step {
                    walk_stmt(st, layouts, map, cursor);
                }
                for inv in invariants {
                    walk_expr(&inv.expr, layouts, map, cursor);
                }
                for s in body {
                    walk_stmt(s, layouts, map, cursor);
                }
            }
            TStmt::Return { value, runtime_ensures, .. } => {
                if let Some(v) = value {
                    walk_expr(v, layouts, map, cursor);
                }
                for ens in runtime_ensures {
                    walk_expr(&ens.expr, layouts, map, cursor);
                }
            }
            TStmt::Block(body) | TStmt::Arena { body, .. } => {
                for s in body {
                    walk_stmt(s, layouts, map, cursor);
                }
            }
            TStmt::Defer { stmt: inner, .. } => walk_stmt(inner, layouts, map, cursor),
            TStmt::StateMachine { blocks, .. } => {
                for b in blocks {
                    for s in &b.stmts {
                        walk_stmt(s, layouts, map, cursor);
                    }
                    if let crate::sema::ir::StateTransition::Branch { cond, .. } = &b.transition {
                        walk_expr(cond, layouts, map, cursor);
                    }
                }
            }
            _ => {}
        }
    }
    for stmt in &func.body {
        walk_stmt(stmt, layouts, &mut map, &mut cursor);
    }
    let aligned = ((cursor + 15) / 16) * 16;
    (map, aligned)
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
    uses_std_net: bool,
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

    let adapter_path = if uses_std_net {
        let pid = std::process::id();
        let mut created = None;
        for _ in 0..1024 {
            let seq = TMP_NET_ADAPTER_COUNTER.fetch_add(1, Ordering::SeqCst);
            let cand = std::env::temp_dir().join(format!("qed_net_adapter_{}_{}.c", pid, seq));
            match OpenOptions::new().write(true).create_new(true).open(&cand) {
                Ok(mut f) => {
                    if let Err(e) = f.write_all(NET_ADAPTER_SRC.as_bytes()) {
                        let _ = fs::remove_file(&cand);
                        let _ = fs::remove_file(&asm_path);
                        return Err(CompileError::new(
                            "E0500",
                            cand.display().to_string(),
                            format!("failed to write net adapter source: {}", e),
                        ));
                    }
                    created = Some(cand);
                    break;
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    let _ = fs::remove_file(&asm_path);
                    return Err(CompileError::new(
                        "E0500",
                        cand.display().to_string(),
                        format!("failed to create net adapter source: {}", e),
                    ));
                }
            }
        }
        match created {
            Some(p) => Some(p),
            None => {
                let _ = fs::remove_file(&asm_path);
                return Err(CompileError::new(
                    "E0500",
                    "net adapter",
                    "failed to allocate a unique temporary net adapter source path",
                ));
            }
        }
    } else {
        None
    };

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
    if let Some(ref adapter) = adapter_path {
        cmd.arg(adapter);
    }
    for cfile in extra_c_files {
        cmd.arg(cfile);
    }
    cmd.arg("-o").arg(output_bin);
    // On Linux ELF, library flags like `-lm` must appear AFTER object/source files!
    let mut has_curl_flag = false;
    for flag in link_flags {
        if flag == "-lcurl" {
            has_curl_flag = true;
        }
        cmd.arg(flag);
    }
    if uses_std_net && !has_curl_flag {
        cmd.arg("-lcurl");
    }

    let output = cmd.output().map_err(|e| {
        if let Some(ref p) = adapter_path {
            let _ = fs::remove_file(p);
        }
        if keep_asm_path.is_none() {
            let _ = fs::remove_file(&asm_path);
        }
        CompileError::new(
            "E0501",
            "linker",
            format!("failed to invoke system C compiler/linker: {}", e),
        )
    })?;

    if keep_asm_path.is_none() {
        let _ = fs::remove_file(&asm_path);
    }
    if let Some(ref p) = adapter_path {
        let _ = fs::remove_file(p);
    }

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let err = CompileError::new(
            "E0502",
            "linker",
            format!("linker failed for target {}:\n{}", target.name(), stderr),
        );
        if uses_std_net {
            let hint = match target {
                Target::Arm64Macos => "std/net needs libcurl development headers and library from the macOS SDK/Xcode Command Line Tools (curl.h + libcurl); install them and retry",
                Target::X86_64Linux => "std/net needs libcurl development headers and library; install libcurl4-openssl-dev (Debian/Ubuntu) or libcurl-devel (Fedora) and retry",
                Target::X86_64Windows => "std/net needs MinGW-w64 libcurl headers and library (curl/curl.h + libcurl) available to gcc; install the matching MinGW libcurl package and retry",
            };
            return Err(err.with_hint(hint));
        }
        return Err(err);
    }

    Ok(())
}
