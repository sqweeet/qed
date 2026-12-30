//! Which generated checks belong to the standard library.
use std::collections::HashSet;

use crate::sema::closures::is_closure_call;
use crate::sema::ir::{TExpr, TExprKind, TFunction};

use super::walk::{each_expr, each_stmt, run_exprs};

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
