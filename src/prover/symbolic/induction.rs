//! Infer that the counter of a loop only moves away from its first value.
//! Failure to prove any premise leaves the usual bounds obligation intact.
use crate::prover::hash::HashSet;
use crate::prover::linear::{Form, LinExpr};
use crate::prover::walk::each_stmt;
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::values::MAX_BYTES;
use super::{FnVerifier, SymState, SymVal};

/// At the head of the loop the variable is at least `first`, or at most.
pub(super) struct Counter {
    slot: usize,
    first: LinExpr,
    up: bool,
}

/// The only write to the counter must be the last statement, `i = i + stride`
/// or `i = i - stride`. A continue before that statement leaves i unchanged.
/// The stride must be a stable scalar, and even the last permitted update must
/// fit i64.
pub(super) fn counter(
    verifier: &mut FnVerifier,
    cond: &TExpr,
    body: &[TStmt],
    step: Option<&TStmt>,
    state: &SymState,
) -> Option<Counter> {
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

    // Every operand of `&&` holds when the body runs.
    let TStmt::StoreLocal { slot: index, value, .. } = step else { return None };
    let index = *index;
    let (op, rhs) = limit_of(cond, index)?;
    if written.contains(&index) {
        return None;
    }
    let TExprKind::Binary { op: change @ (BinOp::Add | BinOp::Sub), lhs: base, rhs: delta, .. } = &value.kind
    else { return None };
    if value.ty != Type::Int || !matches!(base.kind, TExprKind::LoadLocal(i) if i == index) {
        return None;
    }

    let stable = |s: usize| s != index && !written.contains(&s);
    let scalar = |expr: &TExpr| match &expr.kind {
        TExprKind::IntLit(n) => Some(LinExpr::constant(*n as i128)),
        TExprKind::Unary { op: UnaryOp::Neg, expr } => match expr.kind {
            TExprKind::IntLit(n) => Some(LinExpr::constant(-(n as i128))),
            _ => None,
        },
        TExprKind::LoadLocal(s) if stable(*s) => match state.env.get(s) {
            Some(SymVal::Lin(v)) => Some(v.clone()),
            _ => None,
        },
        _ => None,
    };
    let zero = LinExpr::constant(0);
    let stride = scalar(delta)?;
    let stride = if *change == BinOp::Sub { zero.sub(&stride)? } else { stride };
    let Some(SymVal::Lin(first)) = state.env.get(&index) else { return None };

    // The limit may be any expression and may change in the loop: what counts is
    // the last value it can have.
    let up = matches!(op, BinOp::Lt | BinOp::Lte);
    let far = if up { i64::MAX } else { i64::MIN } as i128;
    let limit = match &rhs.kind {
        TExprKind::SliceLen { .. } | TExprKind::StrLen { .. } => LinExpr::constant(if up { MAX_BYTES } else { 0 }),
        _ => scalar(rhs).unwrap_or(LinExpr::constant(far)),
    };
    // Without `=` the counter stops one before the limit.
    let last = far + match op { BinOp::Lt => 1, BinOp::Gt => -1, _ => 0 };
    let (last, reached) = (LinExpr::constant(last), limit.add(&stride)?);
    let premises = match up {
        true => [Form::le(&zero, &stride), Form::le(&reached, &last)],
        false => [Form::le(&stride, &zero), Form::le(&last, &reached)],
    };
    let holds = premises.iter().all(|premise| verifier.proven(state, premise));
    holds.then(|| Counter { slot: index, first: first.clone(), up })
}

/// The comparison `index < limit`, `<=`, `>` or `>=` in a loop condition.
fn limit_of(cond: &TExpr, index: usize) -> Option<(BinOp, &TExpr)> {
    let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind else { return None };
    match (op, &lhs.kind) {
        (BinOp::And, _) => limit_of(lhs, index).or_else(|| limit_of(rhs, index)),
        (BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte, TExprKind::LoadLocal(slot)) if *slot == index => {
            Some((*op, &**rhs))
        }
        _ => None,
    }
}

impl Counter {
    pub fn assume(&self, state: &mut SymState) {
        if let Some(SymVal::Lin(now)) = state.env.get(&self.slot) {
            let form = if self.up { Form::le(&self.first, now) } else { Form::le(now, &self.first) };
            state.assume(form);
        }
    }
}
