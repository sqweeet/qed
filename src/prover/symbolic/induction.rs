//! Infer a nonnegative index at the head of a counted while loop.
//! Failure to prove any premise leaves the usual bounds obligation intact.
use std::collections::HashSet;

use crate::prover::linear::{Form, LinExpr, LinIneq};
use crate::prover::solver::{prove_implication, ProveOutcome};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::{SymState, SymVal};

fn le(state: &SymState, lhs: &LinExpr, rhs: &LinExpr) -> bool {
    let Some(expr) = lhs.sub(rhs) else { return false };
    let goal = Form::Le(LinIneq { expr });
    matches!(
        prove_implication(&state.path_conds, state.has_opaque_assumption, &goal),
        ProveOutcome::Proven
    )
}

fn nonnegative_entry(slot: usize, previous: Option<&TStmt>, state: &SymState) -> bool {
    if let Some(SymVal::Lin(index)) = state.env.get(&slot) {
        return le(state, &LinExpr::constant(0), index);
    }

    // Nonlinear terms have no linear value. For an immediately preceding
    // i = p*p, the input p is still available if it is a different local.
    let Some(TStmt::StoreLocal { slot: dst, value, .. }) = previous else { return false };
    let TExprKind::Binary { op: BinOp::Mul, lhs, rhs, .. } = &value.kind else { return false };
    let (TExprKind::LoadLocal(a), TExprKind::LoadLocal(b)) = (&lhs.kind, &rhs.kind)
    else { return false };
    if *dst != slot || *a == slot || a != b || lhs.ty != Type::Int {
        return false;
    }
    let Some(SymVal::Lin(input)) = state.env.get(a) else { return false };
    let max = i64::MAX.isqrt() as i128;
    le(state, &LinExpr::constant(-max), input) && le(state, input, &LinExpr::constant(max))
}

/// The only write to the counter must be the last statement, i = i + stride.
/// A continue before that statement leaves i unchanged. The bound and stride
/// must be stable scalars, and even the largest permitted update must fit i64.
pub(super) fn nonnegative_counter(
    cond: &TExpr,
    step: &TStmt,
    earlier_writes: &HashSet<usize>,
    previous: Option<&TStmt>,
    state: &SymState,
) -> Option<usize> {
    let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind else { return None };
    let TExprKind::LoadLocal(index) = lhs.kind else { return None };
    if lhs.ty != Type::Int || earlier_writes.contains(&index) {
        return None;
    }
    let max_sum = match op {
        BinOp::Lt => i64::MAX as i128 + 1,
        BinOp::Lte => i64::MAX as i128,
        _ => return None,
    };
    let TStmt::StoreLocal { slot, value, .. } = step else { return None };
    let TExprKind::Binary { op: BinOp::Add, lhs: base, rhs: delta, .. } = &value.kind
    else { return None };
    if *slot != index || !matches!(base.kind, TExprKind::LoadLocal(i) if i == index) {
        return None;
    }

    let stable = |s: usize| s != index && !earlier_writes.contains(&s);
    let scalar = |expr: &TExpr| match expr.kind {
        TExprKind::IntLit(n) => Some(LinExpr::constant(n as i128)),
        TExprKind::LoadLocal(s) if stable(s) => match state.env.get(&s) {
            Some(SymVal::Lin(v)) => Some(v.clone()),
            _ => None,
        },
        _ => None,
    };
    let limit = match &rhs.kind {
        TExprKind::SliceLen { slice } => {
            let TExprKind::LoadLocal(s) = slice.kind else { return None };
            let SymVal::Slice(len) = state.env.get(&s)? else { return None };
            if !stable(s) {
                return None;
            }
            len.clone()
        }
        _ => scalar(rhs)?,
    };
    let stride = scalar(delta)?;
    if nonnegative_entry(index, previous, state)
        && le(state, &LinExpr::constant(0), &stride)
        && le(state, &limit.add(&stride)?, &LinExpr::constant(max_sum))
    {
        Some(index)
    } else {
        None
    }
}

pub(super) fn assume_nonnegative(slot: usize, state: &mut SymState) {
    if let Some(SymVal::Lin(index)) = state.env.get(&slot) {
        if let Some(expr) = index.scale(-1) {
            state.assume(Form::Le(LinIneq { expr }));
        }
    }
}
