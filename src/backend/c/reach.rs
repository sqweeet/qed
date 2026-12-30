//! The functions a program can run. An imported module brings all of its
//! functions, and C would parse the unused ones only to drop them.
use std::collections::{HashMap, HashSet};

use crate::prover::walk::{contracts, each_expr, each_stmt, own_exprs};
use crate::sema::ir::{TExpr, TExprKind, TFunction};

/// Keeps the order of `functions`. Without a `main` or tests everything stays.
pub(super) fn reachable<'a>(functions: &'a [TFunction], tests: &'a [TFunction]) -> Vec<&'a TFunction> {
    let by_symbol: HashMap<&str, &TFunction> = functions.iter().map(|f| (f.sym_name.as_str(), f)).collect();
    let mut open: Vec<&TFunction> = tests.iter().collect();
    if open.is_empty() {
        open.extend(functions.iter().find(|f| f.is_entry_main));
    }
    if open.is_empty() {
        return functions.iter().collect();
    }
    let mut used: HashSet<&str> = open.iter().map(|f| f.sym_name.as_str()).collect();
    while let Some(function) = open.pop() {
        symbols(function, &mut |symbol| {
            if let Some(callee) = by_symbol.get(symbol) {
                if used.insert(symbol) {
                    open.push(callee);
                }
            }
        });
    }
    functions.iter().filter(|f| used.contains(f.sym_name.as_str())).collect()
}

/// Calls `f` for every function that `function` calls or takes the address of.
fn symbols<'a>(function: &'a TFunction, f: &mut dyn FnMut(&'a str)) {
    let mut visit = |e: &'a TExpr| {
        each_expr(e, &mut |e| match &e.kind {
            TExprKind::Call { target_sym, .. } | TExprKind::FuncRef { target_sym } => f(target_sym),
            _ => {}
        });
    };
    each_stmt(&function.body, &mut |stmt| {
        contracts(stmt).iter().for_each(|c| visit(&c.expr));
        own_exprs(stmt, &mut visit);
    });
}
