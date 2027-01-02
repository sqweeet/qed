//! The operations of `u64` that differ from those of `int`.
//!
//! The checker and the prover see `a / b` of two `u64` as any other division
//! and look at the type. The last step before the optimizer writes the
//! operation itself without a sign, so that a pass or a backend that does not
//! know it cannot take it for the one of `int`.
use super::ir::{TExpr, TExprKind, TFunction};
use super::visit::exprs_mut;

pub(crate) fn lower(functions: &mut [TFunction]) {
    for func in functions {
        exprs_mut(&mut func.body, &mut lower_expr);
        func.requires.iter_mut().chain(&mut func.ensures).for_each(|c| super::visit::expr_mut(&mut c.expr, &mut lower_expr));
    }
}

fn lower_expr(expr: &mut TExpr) {
    if let TExprKind::Binary { op, lhs, .. } = &mut expr.kind {
        if lhs.ty.is_u64() {
            *op = op.unsigned();
        }
    }
}
