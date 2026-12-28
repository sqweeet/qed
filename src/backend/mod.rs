pub mod arm64;
pub mod c;
mod embedded;
pub mod link;
mod native;
pub(crate) mod output;
mod toolchain;
pub mod x86_64;
pub mod x86_64_win;

use std::collections::HashMap;

use crate::sema::ir::{CheckedProgram, TExpr, TExprKind, TFunction, TStmt};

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
