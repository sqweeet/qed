//! Generic traversal of IR expressions and statements.

use crate::sema::ir::{TExpr, TExprKind, TStmt};

use super::state::Path;
use super::writes::place;

/// Calls `visit` on every direct operand.
pub(super) fn operands_mut(expr: &mut TExpr, visit: &mut dyn FnMut(&mut TExpr)) {
    use TExprKind::*;
    match &mut expr.kind {
        IntLit(_) | EncodedInt(_) | FloatLit(_) | BoolLit(_) | StrLit(_) | EncryptedStr { .. }
        | NullLit | LoadLocal(_) | Move { .. } | FuncRef { .. } => {}
        Unary { expr, .. } | Cast { expr, .. } | StrLen { expr } => visit(expr),
        BuiltinFree { ptr_expr, .. } => visit(ptr_expr),
        FieldLoad { base, .. } => visit(base),
        SliceLen { slice } | SlicePtr { slice } => visit(slice),
        NewArray { len, .. } | MakeSlice { len, .. } => visit(len),
        Binary { lhs, rhs, .. } => {
            visit(lhs);
            visit(rhs);
        }
        IndexLoad { base, index, .. } => {
            visit(base);
            visit(index);
        }
        BuiltinPrint { args, .. } => args.iter_mut().for_each(visit),
        StrBuild { parts, .. } => parts.iter_mut().for_each(visit),
        ArrayLit { elems, .. } => elems.iter_mut().for_each(visit),
        NewStruct { field_inits, .. } => field_inits.iter_mut().for_each(|(_, _, e)| visit(e)),
        CallIndirect { callee, args } => {
            visit(callee);
            args.iter_mut().for_each(visit);
        }
        Call { args, runtime_requires, .. } => {
            args.iter_mut().for_each(&mut *visit);
            runtime_requires.iter_mut().for_each(|(e, _)| visit(e));
        }
    }
}

/// Visits `expr` and everything inside it.
pub(super) fn each_expr<'e>(expr: &'e TExpr, visit: &mut dyn FnMut(&'e TExpr)) {
    use TExprKind::*;
    visit(expr);
    match &expr.kind {
        IntLit(_) | EncodedInt(_) | FloatLit(_) | BoolLit(_) | StrLit(_) | EncryptedStr { .. }
        | NullLit | LoadLocal(_) | Move { .. } | FuncRef { .. } => {}
        Unary { expr, .. } | Cast { expr, .. } | StrLen { expr } => each_expr(expr, visit),
        BuiltinFree { ptr_expr, .. } => each_expr(ptr_expr, visit),
        FieldLoad { base, .. } => each_expr(base, visit),
        SliceLen { slice } | SlicePtr { slice } => each_expr(slice, visit),
        NewArray { len, .. } | MakeSlice { len, .. } => each_expr(len, visit),
        Binary { lhs, rhs, .. } => {
            each_expr(lhs, visit);
            each_expr(rhs, visit);
        }
        IndexLoad { base, index, .. } => {
            each_expr(base, visit);
            each_expr(index, visit);
        }
        BuiltinPrint { args, .. } => args.iter().for_each(|e| each_expr(e, visit)),
        StrBuild { parts, .. } => parts.iter().for_each(|e| each_expr(e, visit)),
        ArrayLit { elems, .. } => elems.iter().for_each(|e| each_expr(e, visit)),
        NewStruct { field_inits, .. } => field_inits.iter().for_each(|(_, _, e)| each_expr(e, visit)),
        CallIndirect { callee, args } => {
            each_expr(callee, visit);
            args.iter().for_each(|e| each_expr(e, visit));
        }
        Call { args, runtime_requires, .. } => {
            args.iter().for_each(|e| each_expr(e, visit));
            runtime_requires.iter().for_each(|(e, _)| each_expr(e, visit));
        }
    }
}

/// Visits every expression of the statements, nested bodies included.
pub(super) fn each_expr_in(stmts: &[TStmt], visit: &mut dyn FnMut(&TExpr)) {
    for stmt in stmts {
        match stmt {
            TStmt::StoreLocal { value, .. } | TStmt::Expr(value) => each_expr(value, visit),
            TStmt::StoreIndex { base, index, value, .. } => {
                each_expr(base, visit);
                each_expr(index, visit);
                each_expr(value, visit);
            }
            TStmt::StoreField { base, value, .. } => {
                each_expr(base, visit);
                each_expr(value, visit);
            }
            TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => each_expr(cond, visit),
            TStmt::If { cond, then_body, else_body, .. } => {
                each_expr(cond, visit);
                each_expr_in(then_body, visit);
                each_expr_in(else_body.as_deref().unwrap_or_default(), visit);
            }
            TStmt::While { cond, body, .. } => {
                each_expr(cond, visit);
                each_expr_in(body, visit);
            }
            TStmt::For { init, cond, step, body, .. } => {
                for part in init.iter().chain(step) {
                    each_expr_in(std::slice::from_ref(part), visit);
                }
                cond.iter().for_each(|e| each_expr(e, visit));
                each_expr_in(body, visit);
            }
            TStmt::Return { value, .. } => value.iter().for_each(|e| each_expr(e, visit)),
            TStmt::Defer { stmt, .. } => each_expr_in(std::slice::from_ref(stmt), visit),
            TStmt::Arena { body, .. } | TStmt::Block(body) => each_expr_in(body, visit),
            TStmt::StateMachine { blocks, .. } => {
                blocks.iter().for_each(|b| each_expr_in(&b.stmts, visit));
            }
            TStmt::Break
            | TStmt::Continue
            | TStmt::ArenaDestroy { .. }
            | TStmt::DropPtr { .. }
            | TStmt::DropSlice { .. } => {}
        }
    }
}

/// Visits every statement, nested bodies included.
pub(super) fn each_stmt_in(stmts: &[TStmt], visit: &mut dyn FnMut(&TStmt)) {
    for stmt in stmts {
        visit(stmt);
        match stmt {
            TStmt::If { then_body, else_body, .. } => {
                each_stmt_in(then_body, visit);
                each_stmt_in(else_body.as_deref().unwrap_or_default(), visit);
            }
            TStmt::For { init, step, body, .. } => {
                init.iter().chain(step).for_each(|part| each_stmt_in(std::slice::from_ref(part), visit));
                each_stmt_in(body, visit);
            }
            TStmt::Defer { stmt, .. } => each_stmt_in(std::slice::from_ref(stmt), visit),
            TStmt::While { body, .. } | TStmt::Arena { body, .. } | TStmt::Block(body) => each_stmt_in(body, visit),
            TStmt::StateMachine { blocks, .. } => blocks.iter().for_each(|b| each_stmt_in(&b.stmts, visit)),
            _ => {}
        }
    }
}

/// Replaces parameter loads in a contract with the actual arguments.
pub(super) fn substitute(expr: &mut TExpr, args: &[TExpr]) {
    if let TExprKind::LoadLocal(slot) = expr.kind {
        if let Some(arg) = args.get(slot) {
            *expr = arg.clone();
        }
        return;
    }
    // The checks of an inner call are over the parameters of its own callee.
    // They get their arguments when that call is analyzed.
    if let TExprKind::Call { args: inner, .. } = &mut expr.kind {
        inner.iter_mut().for_each(|e| substitute(e, args));
        return;
    }
    operands_mut(expr, &mut |e| substitute(e, args));
}

/// The local whose value `expr` is, looking through casts.
pub(super) fn direct_local(expr: &TExpr) -> Option<usize> {
    match &expr.kind {
        TExprKind::LoadLocal(slot) => Some(*slot),
        TExprKind::Cast { expr, .. } => direct_local(expr),
        _ => None,
    }
}

/// `local.field` as (local, field offset), looking through casts.
pub(super) fn direct_field(expr: &TExpr) -> Option<(usize, usize)> {
    match &expr.kind {
        TExprKind::FieldLoad { base, offset, .. } => match base.kind {
            TExprKind::LoadLocal(slot) => Some((slot, *offset)),
            _ => None,
        },
        TExprKind::Cast { expr, .. } => direct_field(expr),
        _ => None,
    }
}

/// `a.b.c` without calls and indexes.
pub(super) fn path_of(expr: &TExpr) -> Option<Path> {
    match &expr.kind {
        TExprKind::LoadLocal(slot) => Some((*slot, Vec::new())),
        TExprKind::Cast { expr, .. } => path_of(expr),
        TExprKind::FieldLoad { base, offset, .. } => {
            let (slot, mut fields) = path_of(base)?;
            fields.push(place(&base.ty, *offset));
            Some((slot, fields))
        }
        _ => None,
    }
}
