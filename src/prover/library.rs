//! Which checks belong to the standard library, and which to the program that
//! calls it.
use std::collections::{HashMap, HashSet};

use crate::sema::closures::is_closure_call;
use crate::sema::ir::{TExpr, TExprKind, TFunction};

use super::report::{ObligationStatus, ProofObligation};
use super::walk::{each_expr, each_stmt, own_exprs, run_exprs};

/// The function that calls a closure stops if the closure was moved away. If
/// only the library calls it, as in `xs.map(double)`, this is a check of the
/// library. One call in the program itself makes it a check of the program.
pub(super) fn claim_closure_calls(functions: &mut [TFunction], tests: &[TFunction]) {
    let mut called = HashSet::new();
    for func in functions.iter().chain(tests).filter(|func| !func.is_library) {
        let mut visit = |expr: &TExpr| {
            each_expr(expr, &mut |e| match &e.kind {
                TExprKind::Call { callee_key, .. } => {
                    called.insert(callee_key.clone());
                }
                TExprKind::FuncRef { target_sym } => {
                    called.insert(target_sym.clone());
                }
                _ => {}
            })
        };
        func.requires.iter().chain(&func.ensures).for_each(|contract| visit(&contract.expr));
        each_stmt(&func.body, &mut |stmt| run_exprs(stmt, &mut visit));
    }
    for func in functions.iter_mut().filter(|func| is_closure_call(&func.key)) {
        func.is_library = !called.contains(&func.key) && !called.contains(&func.sym_name);
    }
}

/// `unwrap` and `expect` of `Option` and `Result`, by key and by symbol, with
/// what their report entry says.
pub(super) type Unwraps = HashMap<String, (&'static str, &'static str)>;

pub(super) fn find_unwraps(functions: &[TFunction]) -> Unwraps {
    let mut found = Unwraps::new();
    for func in functions.iter().filter(|func| func.is_library) {
        let kind = match func.name.rsplit('.').next() {
            Some("unwrap") => "unwrap",
            Some("expect") => "expect",
            _ => continue,
        };
        let claim = match func.file.as_str() {
            "option.qed" => "the value is not None",
            _ => "the value is not Err",
        };
        found.insert(func.key.clone(), (kind, claim));
        found.insert(func.sym_name.clone(), (kind, claim));
    }
    found
}

/// The panic in `unwrap()` names the line of the caller, so a call in the
/// program is a claim of the program, which nothing here tries to prove.
/// Contracts are left out: one that is not proven has its own entry, and a
/// proven one never runs. The calls in a `test` block are part of the test.
pub(super) fn unwraps_of(func: &TFunction, unwraps: &Unwraps) -> Vec<ProofObligation> {
    let mut found = Vec::new();
    if func.is_library || func.is_test || unwraps.is_empty() {
        return found;
    }
    each_stmt(&func.body, &mut |stmt| {
        own_exprs(stmt, &mut |expr| {
            each_expr(expr, &mut |e| {
                let target = match &e.kind {
                    TExprKind::Call { callee_key, .. } => callee_key,
                    TExprKind::FuncRef { target_sym } => target_sym,
                    _ => return,
                };
                let Some(&(kind, claim)) = unwraps.get(target) else { return };
                found.push(ProofObligation {
                    function: func.name.clone(),
                    kind: kind.to_string(),
                    description: claim.to_string(),
                    file: func.file.clone(),
                    line: e.span.line,
                    status: ObligationStatus::Asserted,
                    counterexample: None,
                    missing: None,
                });
            })
        })
    });
    found
}
