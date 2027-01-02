//! One traversal of the typed IR for passes that rewrite single expressions.
use super::ir::{StateTransition, TExpr, TExprKind, TStmt};

/// Calls `f` for every expression in `stmts`, outer expressions first.
pub fn exprs_mut(stmts: &mut [TStmt], f: &mut dyn FnMut(&mut TExpr)) {
    nodes_mut(stmts, &mut |_| {}, f);
}

/// Calls `g` for every statement as well, before `f` sees its expressions.
pub fn nodes_mut(stmts: &mut [TStmt], g: &mut dyn FnMut(&mut TStmt), f: &mut dyn FnMut(&mut TExpr)) {
    for s in stmts {
        stmt_mut(s, g, f);
    }
}

fn stmt_mut(s: &mut TStmt, g: &mut dyn FnMut(&mut TStmt), f: &mut dyn FnMut(&mut TExpr)) {
    g(s);
    match s {
        TStmt::StoreLocal { value: e, .. }
        | TStmt::Expr(e)
        | TStmt::Prove { cond: e, .. }
        | TStmt::Assert { cond: e, .. } => expr_mut(e, f),
        TStmt::StoreIndex { base, index, value, .. } => {
            expr_mut(base, f);
            expr_mut(index, f);
            expr_mut(value, f);
        }
        TStmt::StoreField { base, value, .. } => {
            expr_mut(base, f);
            expr_mut(value, f);
        }
        TStmt::If { cond, then_body, else_body, .. } => {
            expr_mut(cond, f);
            nodes_mut(then_body, g, f);
            nodes_mut(else_body.as_deref_mut().unwrap_or_default(), g, f);
        }
        TStmt::While { cond, invariants, body, .. } => {
            expr_mut(cond, f);
            invariants.iter_mut().for_each(|c| expr_mut(&mut c.expr, f));
            nodes_mut(body, g, f);
        }
        TStmt::For { init, cond, step, invariants, body, .. } => {
            init.iter_mut().chain(step).for_each(|s| stmt_mut(s, g, f));
            cond.iter_mut().for_each(|c| expr_mut(c, f));
            invariants.iter_mut().for_each(|c| expr_mut(&mut c.expr, f));
            nodes_mut(body, g, f);
        }
        TStmt::Return { value, runtime_ensures, .. } => {
            value.iter_mut().for_each(|v| expr_mut(v, f));
            runtime_ensures.iter_mut().for_each(|c| expr_mut(&mut c.expr, f));
        }
        TStmt::Block(body) | TStmt::Arena { body, .. } => nodes_mut(body, g, f),
        TStmt::Defer { stmt, .. } => stmt_mut(stmt, g, f),
        TStmt::StateMachine { blocks, .. } => {
            for b in blocks {
                nodes_mut(&mut b.stmts, g, f);
                if let StateTransition::Branch { cond, .. } = &mut b.transition {
                    expr_mut(cond, f);
                }
            }
        }
        TStmt::Break
        | TStmt::Continue
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. } => {}
    }
}

/// Do the statements store into the slot, also inside of other statements?
pub fn stores_into(stmts: &[TStmt], slot: usize) -> bool {
    let any = |body: &[TStmt]| stores_into(body, slot);
    stmts.iter().any(|stmt| match stmt {
        TStmt::StoreLocal { slot: to, .. } | TStmt::DropPtr { slot: to, .. } | TStmt::DropSlice { slot: to, .. } => {
            *to == slot
        }
        TStmt::If { then_body, else_body, .. } => any(then_body) || else_body.as_deref().is_some_and(any),
        TStmt::While { body, .. } | TStmt::Block(body) | TStmt::Arena { body, .. } => any(body),
        TStmt::For { init, step, body, .. } => {
            init.iter().chain(step).any(|s| any(std::slice::from_ref(s))) || any(body)
        }
        TStmt::Defer { stmt, .. } => any(std::slice::from_ref(stmt)),
        TStmt::StateMachine { .. } => true,
        TStmt::Expr(_)
        | TStmt::Prove { .. }
        | TStmt::Assert { .. }
        | TStmt::StoreField { .. }
        | TStmt::StoreIndex { .. }
        | TStmt::Return { .. }
        | TStmt::Break
        | TStmt::Continue
        | TStmt::ArenaDestroy { .. } => false,
    })
}

pub fn expr_mut(e: &mut TExpr, f: &mut dyn FnMut(&mut TExpr)) {
    f(e);
    operands_mut(e, &mut |operand| expr_mut(operand, f));
}

/// Calls `f` for the direct operands of `e`, in the order they run.
pub fn operands_mut(e: &mut TExpr, f: &mut dyn FnMut(&mut TExpr)) {
    match &mut e.kind {
        TExprKind::Unary { expr: inner, .. }
        | TExprKind::Cast { expr: inner, .. }
        | TExprKind::BuiltinFree { ptr_expr: inner, .. }
        | TExprKind::SliceLen { slice: inner }
        | TExprKind::SlicePtr { slice: inner }
        | TExprKind::StrLen { expr: inner }
        | TExprKind::NewArray { len: inner, .. }
        | TExprKind::MakeSlice { len: inner, .. }
        | TExprKind::FieldLoad { base: inner, .. } => f(inner),
        TExprKind::Binary { lhs: a, rhs: b, .. } | TExprKind::IndexLoad { base: a, index: b, .. } => {
            f(a);
            f(b);
        }
        TExprKind::Call { args, runtime_requires, .. } => {
            args.iter_mut().for_each(|a| f(a));
            runtime_requires.iter_mut().for_each(|(cond, _)| f(cond));
        }
        TExprKind::CallIndirect { callee, args } => {
            f(callee);
            args.iter_mut().for_each(|a| f(a));
        }
        TExprKind::BuiltinPrint { args: list, .. }
        | TExprKind::StrBuild { parts: list, .. }
        | TExprKind::ArrayLit { elems: list, .. } => list.iter_mut().for_each(|a| f(a)),
        TExprKind::NewStruct { field_inits, .. } => field_inits.iter_mut().for_each(|(_, _, v)| f(v)),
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
    }
}
