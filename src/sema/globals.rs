//! The start of a program: variables of modules whose first value is computed.
//!
//! `let names: *Vec<str> = new_vec();` becomes a function that assigns the
//! variable. `main` and every test first call the function `START`, which runs
//! these functions once: imported modules first, then in the order of the text.
use std::collections::HashMap;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::{
    AssignOp, AssignTarget, BinOp, Block, ConstDecl, Expr, ExprKind, FunctionDecl, ModuleAst, Stmt, Type,
};
use crate::syntax::loader::{LoadedModule, Program};

use super::global_use::{Access, Place, Uses};
use super::ir::{CheckedProgram, ConstVal};
use super::types::canonical_struct_key as function_key;

/// Names that no program can write by accident.
const START: &str = "__qed_start";
const STARTED: &str = "__qed_started";

fn setter(name: &str) -> String {
    format!("__qed_init_{name}")
}

/// The modules in the order in which their variables get values: every module
/// after the ones it imports, unless they import each other.
pub(super) fn start_order(program: &Program) -> Vec<usize> {
    let mut order = Vec::new();
    let mut seen = vec![false; program.modules.len()];
    for first in 0..program.modules.len() {
        let mut work = vec![(first, false)];
        while let Some((id, is_done)) = work.pop() {
            if is_done {
                order.push(id);
                continue;
            }
            if std::mem::replace(&mut seen[id], true) {
                continue;
            }
            work.push((id, true));
            let module = &program.modules[id];
            let mut imports: Vec<usize> = module.imports.values().copied().collect();
            imports.extend(module.imported_symbols.values().map(|(id, _)| *id));
            // The loader numbers modules in the order of the text.
            imports.sort_unstable_by(|a, b| b.cmp(a));
            work.extend(imports.into_iter().map(|id| (id, false)));
        }
    }
    order
}

/// Adds the functions that give the variables their first values.
pub(super) fn add_start(program: &mut Program) {
    let mut calls = Vec::new();
    for id in start_order(program) {
        let module = &program.modules[id];
        let at_start: Vec<usize> =
            (0..module.ast.consts.len()).filter(|&i| needs_code(program, module, &module.ast.consts[i])).collect();
        let ast = &mut program.modules[id].ast;
        for index in at_start {
            let decl = &mut ast.consts[index];
            decl.at_start = true;
            if decl.ty.is_none() && is_text(&decl.value) {
                decl.ty = Some(Type::Str);
            }
            let (name, span) = (setter(&decl.name), decl.span);
            let set = assign(&decl.name, decl.value.clone(), span);
            ast.functions.push(function(name.clone(), vec![set], span));
            calls.push((id, name, span));
        }
    }
    if calls.is_empty() {
        return;
    }
    for module in &mut program.modules {
        let mains = module.ast.functions.iter_mut().filter(|f| module.id == 0 && f.name == "main");
        let bodies = mains.map(|f| (&mut f.body, f.span));
        for (body, span) in bodies.chain(module.ast.tests.iter_mut().map(|t| (&mut t.body, t.span))) {
            body.stmts.insert(0, call(0, START, span));
        }
    }
    add_guard(&mut program.modules[0].ast, calls);
}

/// Every module knows the others by these names.
fn alias(module: usize) -> String {
    format!("__m{module}")
}

/// `if __qed_started == 0 { __qed_started = 1; ... }`
fn add_guard(ast: &mut ModuleAst, calls: Vec<(usize, String, Span)>) {
    let span = calls[0].2;
    let expr = |kind| Expr { kind, span };
    let word = |n| expr(ExprKind::IntLit(n));
    let mut then_block = vec![assign(STARTED, word(1), span)];
    then_block.extend(calls.into_iter().map(|(module, name, span)| call(module, &name, span)));
    let lhs = Box::new(expr(ExprKind::Var(STARTED.to_string())));
    let cond = expr(ExprKind::Binary { op: BinOp::Eq, lhs, rhs: Box::new(word(0)) });
    let guard = Stmt::If { cond, then_block: Block { stmts: then_block, span }, else_branch: None, span };
    ast.functions.push(function(START.to_string(), vec![guard], span));
    let value = word(0);
    ast.consts.push(ConstDecl { is_var: true, at_start: false, name: STARTED.to_string(), ty: None, value, span });
}

fn assign(name: &str, value: Expr, span: Span) -> Stmt {
    Stmt::Assign { target: AssignTarget::Var(name.to_string()), op: AssignOp::Assign, value, span }
}

fn call(module: usize, name: &str, span: Span) -> Stmt {
    let kind = ExprKind::Call { module: Some(alias(module)), name: name.to_string(), type_args: vec![], args: vec![] };
    Stmt::Expr { expr: Expr { kind, span }, span }
}

fn function(name: String, stmts: Vec<Stmt>, span: Span) -> FunctionDecl {
    FunctionDecl {
        strict: false,
        name,
        type_params: Vec::new(),
        bounds: Vec::new(),
        params: Vec::new(),
        return_type: Type::Void,
        requires: Vec::new(),
        ensures: Vec::new(),
        body: Block { stmts, span },
        span,
    }
}

/// Is the first value more than a number that the compiler can work out?
fn needs_code(program: &Program, module: &LoadedModule, decl: &ConstDecl) -> bool {
    if !decl.is_var {
        return false;
    }
    let is_plain = match &decl.ty {
        None => true,
        Some(Type::Int | Type::U8 | Type::Float | Type::Bool) => true,
        Some(Type::Struct(alias, name)) => {
            let from = match alias {
                Some(alias) => module.imports.get(alias).copied(),
                None => module.imported_symbols.get(name).map(|(id, _)| *id),
            };
            let own = alias.is_none().then_some(module.id);
            let mut enums = own.into_iter().chain(from).flat_map(|id| &program.modules[id].ast.enums);
            enums.any(|e| e.name == *name && e.variants.iter().all(|v| v.payload.is_none()))
        }
        Some(_) => false,
    };
    !is_plain || is_text(&decl.value) || !is_simple(module, &decl.value)
}

fn is_text(value: &Expr) -> bool {
    matches!(value.kind, ExprKind::StrLit(_) | ExprKind::FormatStr { .. })
}

/// Made of literals, constants and operators only.
fn is_simple(module: &LoadedModule, value: &Expr) -> bool {
    let simple = |e: &Expr| is_simple(module, e);
    match &value.kind {
        ExprKind::IntLit(_) | ExprKind::FloatLit(_) | ExprKind::BoolLit(_) | ExprKind::StrLit(_) => true,
        ExprKind::Var(name) => !module.ast.consts.iter().any(|c| c.is_var && c.name == *name),
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => simple(expr),
        ExprKind::Binary { lhs, rhs, .. } => simple(lhs) && simple(rhs),
        ExprKind::FieldAccess { base, .. } => simple(base),
        ExprKind::Index { base, index } => simple(base) && simple(index),
        ExprKind::ArrayLit { elems } => elems.iter().all(simple),
        _ => false,
    }
}

/// A first value must not use a variable that gets its own value later.
pub(super) fn check_order(
    program: &Program,
    consts: &HashMap<(usize, String), ConstVal>,
    checked: &CheckedProgram,
) -> Result<(), CompileError> {
    let mut waiting = Vec::new();
    for id in start_order(program) {
        for decl in program.modules[id].ast.consts.iter().filter(|c| c.at_start) {
            if let Some(ConstVal::Var { sym, offset, .. }) = consts.get(&(id, decl.name.clone())) {
                waiting.push((id, decl, Place { sym: sym.clone(), offset: *offset }));
            }
        }
    }
    if waiting.is_empty() {
        return Ok(());
    }
    let uses = Uses::of_program(checked);
    for (at, (id, decl, own)) in waiting.iter().enumerate() {
        let module = &program.modules[*id];
        let used = uses.of(&function_key(*id, &setter(&decl.name)));
        let is_early = |(place, access): (&Place, &Access)| {
            waiting[at..].iter().find(|(_, _, later)| later == place && (later != own || access.reads)).map(|w| w.1)
        };
        let Some(later) = used.iter().find_map(is_early) else { continue };
        return Err(CompileError::with_span(
            "E0320",
            &module.display_name,
            &module.source,
            decl.span,
            format!("the first value of '{}' uses '{}', which has no value yet", decl.name, later.name),
        )
        .with_hint("variables get their first values from top to bottom, those of imported modules first"));
    }
    Ok(())
}
