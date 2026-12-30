//! Which checks must stay in the program. A statement can be verified more
//! than once: a loop step at every `continue`, a deferred statement at every
//! exit. A check goes away only if every visit proved it, and code that was
//! never visited keeps all of its checks.
use crate::diagnostics::Span;
use crate::sema::ir::{TContract, TExpr, TExprKind, TFuncRef, TStmt};
use crate::syntax::ast::Type;
use std::collections::HashMap as Table;

use super::hash::HashMap;
use super::walk::{each_expr_mut, each_stmt_mut, own_exprs_mut};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Check {
    Divisor,
    Length,
    Load,
    Store,
    Prove,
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

    fn needed(&self, span: Span, check: Check) -> bool {
        self.0.get(&(span.start, span.end, check)).copied().unwrap_or(true)
    }

    /// Writes the result of the verification into the body of a function.
    pub(super) fn apply(
        &self,
        body: &mut [TStmt],
        ensures: &[TContract],
        registry: &Table<String, TFuncRef>,
        file: &str,
    ) {
        each_stmt_mut(body, &mut |stmt| {
            own_exprs_mut(stmt, &mut |e| each_expr_mut(e, &mut |e| self.apply_expr(e, registry, file)));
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
                        arm(&mut inv.expr, registry, file, &[]);
                    }
                }
                TStmt::Return { span, runtime_ensures, .. } => {
                    let failed = ensures.iter().enumerate();
                    *runtime_ensures = failed
                        .filter(|(i, _)| self.needed(*span, Check::Ensures(*i)))
                        .map(|(_, ens)| {
                            let mut ens = TContract { runtime_check: true, ..ens.clone() };
                            arm(&mut ens.expr, registry, file, &[]);
                            ens
                        })
                        .collect();
                }
                _ => {}
            }
        });
    }

    fn apply_expr(&self, expr: &mut TExpr, registry: &Table<String, TFuncRef>, file: &str) {
        let span = expr.span;
        set_checks(expr, &|check| self.needed(span, check));
        add_requires(expr, registry, file, &[], &|i| self.needed(span, Check::Requires(i)));
    }
}

fn set_checks(expr: &mut TExpr, needed: &dyn Fn(Check) -> bool) {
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

/// The preconditions keep the form they have in the callee, over its parameter
/// slots. The memory pass replaces those by the evaluated arguments.
fn add_requires(
    expr: &mut TExpr,
    registry: &Table<String, TFuncRef>,
    file: &str,
    path: &[&str],
    needed: &dyn Fn(usize) -> bool,
) {
    let line = expr.span.line;
    let TExprKind::Call { callee_key, args, runtime_requires, .. } = &mut expr.kind else { return };
    let Some(callee) = registry.get(callee_key) else { return };
    // A contract that calls itself has no end, so its inner calls go unchecked.
    if path.len() >= 3 && path.contains(&callee_key.as_str()) {
        return;
    }
    let path: Vec<&str> = path.iter().copied().chain([callee_key.as_str()]).collect();
    let failed = callee.requires.iter().enumerate().filter(|(i, _)| needed(*i));
    *runtime_requires = failed
        .map(|(_, req)| {
            let mut cond = req.expr.clone();
            arm(&mut cond, registry, file, &path);
            let (text, name) = (&req.raw_text, &callee.display_name);
            (cond, format!("precondition '{text}' of '{name}' failed at {file}:{line}"))
        })
        .collect();
    if !runtime_requires.is_empty() {
        args.iter_mut().zip(&callee.param_types).for_each(|(arg, param)| pass_address(arg, param));
    }
}

/// The memory pass saves the arguments of such a call, because the checks read
/// them too. The receiver of `value.method()` is a place, and the callee would
/// write into the saved copy.
fn pass_address(arg: &mut TExpr, param: &Type) {
    let is_place = matches!(
        arg.kind,
        TExprKind::LoadLocal(_) | TExprKind::FieldLoad { .. } | TExprKind::IndexLoad { .. }
    );
    if is_place && arg.ty.is_value_struct() && matches!(param, Type::Pointer(_)) {
        let kind = TExprKind::Cast {
            from_ty: arg.ty.clone(),
            to_ty: param.clone(),
            expr: Box::new(arg.clone()),
        };
        *arg = TExpr { kind, ty: param.clone(), span: arg.span };
    }
}

/// A contract that is evaluated at run time was not verified itself, so it
/// checks everything it does. `path` has the callees whose contracts are
/// around this one.
fn arm(expr: &mut TExpr, registry: &Table<String, TFuncRef>, file: &str, path: &[&str]) {
    each_expr_mut(expr, &mut |e| {
        set_checks(e, &|_| true);
        add_requires(e, registry, file, path, &|_| true);
    });
}
