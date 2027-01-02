//! Which checks must stay in the program. A statement can be verified more
//! than once: a loop step at every `continue`, a deferred statement at every
//! exit. A check goes away only if every visit proved it, and code that was
//! never visited keeps all of its checks.
use crate::diagnostics::Span;
use crate::sema::ir::{TContract, TExpr, TExprKind, TStmt};

use super::contracts::Contracts;
use super::hash::HashMap;
use super::walk::{each_expr_mut, each_stmt_mut, own_exprs_mut};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Check {
    Divisor,
    Length,
    Load,
    Store,
    Prove,
    /// The function value of a call is not empty.
    Filled,
    /// Never needed: the checks of a cast to an enum are in every `match`.
    Variant,
    /// Index in the list of contracts of the loop, callee or function.
    Invariant(usize),
    /// The same after an iteration. The program has one check for both, but a
    /// counterexample is about one of them.
    Preserved(usize),
    Requires(usize),
    Ensures(usize),
}

#[derive(Debug, Default)]
pub(super) struct Checks(HashMap<(usize, usize, Check), bool>);

impl Checks {
    pub(super) fn visit(&mut self, span: Span, check: Check, proven: bool) {
        *self.0.entry((span.start, span.end, check)).or_insert(false) |= !proven;
    }

    pub(super) fn needed(&self, span: Span, check: Check) -> bool {
        self.0.get(&(span.start, span.end, check)).copied().unwrap_or(true)
    }

    /// Writes the result of the verification into the body of a function.
    pub(super) fn apply(
        &self,
        body: &mut [TStmt],
        ensures: &[TContract],
        contracts: &mut Contracts,
    ) {
        each_stmt_mut(body, &mut |stmt| {
            own_exprs_mut(stmt, &mut |e| each_expr_mut(e, &mut |e| self.apply_expr(e, contracts)));
            match stmt {
                TStmt::StoreIndex { is_slice, check_bounds, span, .. } => {
                    *check_bounds = *is_slice && self.needed(*span, Check::Store);
                }
                TStmt::Prove { emit_runtime_check, runtime_failure, span, .. } => {
                    *emit_runtime_check = self.needed(*span, Check::Prove);
                    if !*emit_runtime_check {
                        // The inliner takes a message for a check it has to keep.
                        *runtime_failure = None;
                    }
                }
                TStmt::While { invariants, span, .. } | TStmt::For { invariants, span, .. } => {
                    for (i, inv) in invariants.iter_mut().enumerate() {
                        inv.runtime_check = self.needed(*span, Check::Invariant(i));
                        if inv.runtime_check {
                            contracts.arm_invariant(&mut inv.expr);
                        }
                    }
                }
                TStmt::Return { span, runtime_ensures, .. } => {
                    let failed = ensures.iter().enumerate();
                    *runtime_ensures = failed
                        .filter(|(i, _)| self.needed(*span, Check::Ensures(*i)))
                        .map(|(_, ens)| {
                            let mut ens = TContract { runtime_check: true, ..ens.clone() };
                            contracts.arm(&mut ens.expr);
                            ens
                        })
                        .collect();
                }
                _ => {}
            }
        });
    }

    fn apply_expr(&self, expr: &mut TExpr, contracts: &mut Contracts) {
        let span = expr.span;
        set_checks(expr, &|check| self.needed(span, check));
        contracts.add_requires(expr, &|i| self.needed(span, Check::Requires(i)));
    }
}

pub(super) fn set_checks(expr: &mut TExpr, needed: &dyn Fn(Check) -> bool) {
    use crate::syntax::ast::BinOp;
    let integer = expr.ty.is_integer();
    match &mut expr.kind {
        TExprKind::Binary { op: BinOp::Div | BinOp::Mod, check_div_zero, .. } if integer => {
            *check_div_zero = needed(Check::Divisor);
        }
        TExprKind::IndexLoad { is_slice, check_bounds, .. } => {
            *check_bounds = *is_slice && needed(Check::Load);
        }
        TExprKind::NewArray { check_non_neg, .. } | TExprKind::MakeSlice { check_non_neg, .. } => {
            *check_non_neg = needed(Check::Length);
        }
        _ => {}
    }
}
