//! Walks over the typed IR. Every kind is listed, so that a new one cannot be
//! skipped silently by an analysis the proofs rely on.
use crate::sema::ir::{TContract, TExpr, TExprKind, TStmt};

/// Calls `f` for the direct parts of an expression in evaluation order.
pub(crate) fn parts<'a>(expr: &'a TExpr, f: &mut dyn FnMut(&'a TExpr)) {
    match &expr.kind {
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_)
        | TExprKind::Move { .. }
        | TExprKind::FuncRef { .. } => {}
        TExprKind::Unary { expr: e, .. }
        | TExprKind::Cast { expr: e, .. }
        | TExprKind::FieldLoad { base: e, .. }
        | TExprKind::SliceLen { slice: e }
        | TExprKind::SlicePtr { slice: e }
        | TExprKind::StrLen { expr: e }
        | TExprKind::NewArray { len: e, .. }
        | TExprKind::MakeSlice { len: e, .. }
        | TExprKind::BuiltinFree { ptr_expr: e, .. } => f(e),
        TExprKind::Binary { lhs: a, rhs: b, .. } | TExprKind::IndexLoad { base: a, index: b, .. } => {
            f(a);
            f(b);
        }
        TExprKind::BuiltinPrint { args, .. }
        | TExprKind::ArrayLit { elems: args, .. }
        | TExprKind::StrBuild { parts: args, .. } => args.iter().for_each(f),
        TExprKind::Call { args, runtime_requires, .. } => {
            args.iter().for_each(&mut *f);
            runtime_requires.iter().for_each(|(cond, _)| f(cond));
        }
        TExprKind::CallIndirect { callee, args } => {
            f(callee);
            args.iter().for_each(f);
        }
        TExprKind::NewStruct { field_inits, .. } => field_inits.iter().for_each(|(_, _, e)| f(e)),
    }
}

pub(super) fn parts_mut(expr: &mut TExpr, f: &mut dyn FnMut(&mut TExpr)) {
    match &mut expr.kind {
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_)
        | TExprKind::Move { .. }
        | TExprKind::FuncRef { .. } => {}
        TExprKind::Unary { expr: e, .. }
        | TExprKind::Cast { expr: e, .. }
        | TExprKind::FieldLoad { base: e, .. }
        | TExprKind::SliceLen { slice: e }
        | TExprKind::SlicePtr { slice: e }
        | TExprKind::StrLen { expr: e }
        | TExprKind::NewArray { len: e, .. }
        | TExprKind::MakeSlice { len: e, .. }
        | TExprKind::BuiltinFree { ptr_expr: e, .. } => f(e),
        TExprKind::Binary { lhs: a, rhs: b, .. } | TExprKind::IndexLoad { base: a, index: b, .. } => {
            f(a);
            f(b);
        }
        TExprKind::BuiltinPrint { args, .. }
        | TExprKind::ArrayLit { elems: args, .. }
        | TExprKind::StrBuild { parts: args, .. } => args.iter_mut().for_each(f),
        TExprKind::Call { args, runtime_requires, .. } => {
            args.iter_mut().for_each(&mut *f);
            runtime_requires.iter_mut().for_each(|(cond, _)| f(cond));
        }
        TExprKind::CallIndirect { callee, args } => {
            f(callee);
            args.iter_mut().for_each(f);
        }
        TExprKind::NewStruct { field_inits, .. } => {
            field_inits.iter_mut().for_each(|(_, _, e)| f(e));
        }
    }
}

/// Calls `f` for the expression and everything inside it.
pub(crate) fn each_expr<'a>(expr: &'a TExpr, f: &mut dyn FnMut(&'a TExpr)) {
    f(expr);
    parts(expr, &mut |e| each_expr(e, f));
}

pub(super) fn each_expr_mut(expr: &mut TExpr, f: &mut dyn FnMut(&mut TExpr)) {
    parts_mut(expr, &mut |e| each_expr_mut(e, f));
    f(expr);
}

/// Calls `f` for the statements directly inside a statement.
pub(crate) fn nested<'a>(stmt: &'a TStmt, f: &mut dyn FnMut(&'a TStmt)) {
    match stmt {
        TStmt::If { then_body, else_body, .. } => {
            then_body.iter().for_each(&mut *f);
            else_body.iter().flatten().for_each(f);
        }
        TStmt::While { body, .. } | TStmt::Arena { body, .. } | TStmt::Block(body) => {
            body.iter().for_each(f);
        }
        TStmt::For { init, step, body, .. } => {
            init.iter().for_each(|s| f(s));
            step.iter().for_each(|s| f(s));
            body.iter().for_each(f);
        }
        TStmt::Defer { stmt, .. } => f(stmt),
        TStmt::StateMachine { blocks, .. } => blocks.iter().flat_map(|b| &b.stmts).for_each(f),
        TStmt::StoreLocal { .. }
        | TStmt::StoreIndex { .. }
        | TStmt::StoreField { .. }
        | TStmt::Expr(_)
        | TStmt::Prove { .. }
        | TStmt::Assert { .. }
        | TStmt::Return { .. }
        | TStmt::Break
        | TStmt::Continue
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. } => {}
    }
}

/// Calls `f` for the expressions a statement evaluates itself. Contracts are
/// left out: they are pure and may never run.
pub(crate) fn own_exprs<'a>(stmt: &'a TStmt, f: &mut dyn FnMut(&'a TExpr)) {
    match stmt {
        TStmt::StoreLocal { value: e, .. }
        | TStmt::Expr(e)
        | TStmt::Prove { cond: e, .. }
        | TStmt::Assert { cond: e, .. }
        | TStmt::If { cond: e, .. }
        | TStmt::While { cond: e, .. } => f(e),
        TStmt::StoreIndex { base, index, value, .. } => {
            f(value);
            f(base);
            f(index);
        }
        TStmt::StoreField { base, value, .. } => {
            f(value);
            f(base);
        }
        TStmt::For { cond, .. } => cond.iter().for_each(f),
        TStmt::Return { value, .. } => value.iter().for_each(f),
        TStmt::Break
        | TStmt::Continue
        | TStmt::Defer { .. }
        | TStmt::Arena { .. }
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. }
        | TStmt::Block(_)
        | TStmt::StateMachine { .. } => {}
    }
}

/// The contracts a statement may have to check while it runs.
pub(crate) fn contracts(stmt: &TStmt) -> &[TContract] {
    match stmt {
        TStmt::Return { runtime_ensures: c, .. }
        | TStmt::While { invariants: c, .. }
        | TStmt::For { invariants: c, .. } => c,
        _ => &[],
    }
}

/// `own_exprs`, and the contracts of the statement.
pub(crate) fn run_exprs<'a>(stmt: &'a TStmt, f: &mut dyn FnMut(&'a TExpr)) {
    own_exprs(stmt, f);
    contracts(stmt).iter().for_each(|contract| f(&contract.expr));
}

/// Calls `f` for every statement, outer ones first.
pub(crate) fn each_stmt<'a>(stmts: &'a [TStmt], f: &mut dyn FnMut(&'a TStmt)) {
    fn one<'a>(stmt: &'a TStmt, f: &mut dyn FnMut(&'a TStmt)) {
        f(stmt);
        nested(stmt, &mut |s| one(s, f));
    }
    stmts.iter().for_each(|s| one(s, f));
}

/// Calls `f` for every statement, inner ones first.
pub(super) fn each_stmt_mut(stmts: &mut [TStmt], f: &mut dyn FnMut(&mut TStmt)) {
    for stmt in stmts {
        match stmt {
            TStmt::If { then_body, else_body, .. } => {
                each_stmt_mut(then_body, f);
                each_stmt_mut(else_body.as_deref_mut().unwrap_or_default(), f);
            }
            TStmt::While { body, .. } | TStmt::Arena { body, .. } | TStmt::Block(body) => {
                each_stmt_mut(body, f);
            }
            TStmt::For { init, step, body, .. } => {
                for s in init.iter_mut().chain(step) {
                    each_stmt_mut(std::slice::from_mut(&mut **s), f);
                }
                each_stmt_mut(body, f);
            }
            TStmt::Defer { stmt, .. } => each_stmt_mut(std::slice::from_mut(&mut **stmt), f),
            _ => {}
        }
        f(stmt);
    }
}

pub(super) fn own_exprs_mut(stmt: &mut TStmt, f: &mut dyn FnMut(&mut TExpr)) {
    match stmt {
        TStmt::StoreLocal { value: e, .. }
        | TStmt::Expr(e)
        | TStmt::Prove { cond: e, .. }
        | TStmt::Assert { cond: e, .. }
        | TStmt::If { cond: e, .. }
        | TStmt::While { cond: e, .. } => f(e),
        TStmt::StoreIndex { base, index, value, .. } => {
            f(value);
            f(base);
            f(index);
        }
        TStmt::StoreField { base, value, .. } => {
            f(value);
            f(base);
        }
        TStmt::For { cond, .. } => cond.iter_mut().for_each(f),
        TStmt::Return { value, .. } => value.iter_mut().for_each(f),
        TStmt::Break
        | TStmt::Continue
        | TStmt::Defer { .. }
        | TStmt::Arena { .. }
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. }
        | TStmt::Block(_)
        | TStmt::StateMachine { .. } => {}
    }
}
