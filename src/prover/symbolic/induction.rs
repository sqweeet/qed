//! Infer a nonnegative index at the head of a counted while loop.
//! Failure to prove any premise leaves the usual bounds obligation intact.
use crate::prover::hash::HashSet;
use crate::prover::linear::{Form, LinExpr};
use crate::prover::walk::each_stmt;
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::{FnVerifier, SymState, SymVal};

/// The only write to the counter must be the last statement, i = i + stride.
/// A continue before that statement leaves i unchanged. The bound and stride
/// must be stable scalars, and even the largest permitted update must fit i64.
pub(super) fn nonnegative_counter(
    verifier: &mut FnVerifier,
    cond: &TExpr,
    body: &[TStmt],
    step: Option<&TStmt>,
    state: &SymState,
) -> Option<usize> {
    let (step, earlier) = match step {
        Some(step) => (step, body),
        None => body.split_last()?,
    };
    let mut written = HashSet::default();
    each_stmt(earlier, &mut |stmt| {
        if let TStmt::StoreLocal { slot, .. } = stmt {
            written.insert(*slot);
        }
    });

    let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind else { return None };
    let TExprKind::LoadLocal(index) = lhs.kind else { return None };
    if lhs.ty != Type::Int || written.contains(&index) {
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

    let stable = |s: usize| s != index && !written.contains(&s);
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
    let Some(SymVal::Lin(first)) = state.env.get(&index) else { return None };
    let largest = limit.add(&stride)?;
    let premises = [
        Form::non_negative(first),
        Form::non_negative(&stride),
        Form::le(&largest, &LinExpr::constant(max_sum)),
    ];
    premises.iter().all(|premise| verifier.proven(state, premise)).then_some(index)
}

pub(super) fn assume_nonnegative(slot: usize, state: &mut SymState) {
    if let Some(SymVal::Lin(index)) = state.env.get(&slot) {
        let form = Form::non_negative(index);
        state.assume(form);
    }
}
