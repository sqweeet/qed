//! Variables of a module belong to the main thread (`E0421`): no function that
//! another thread may run reads or changes them, however it gets there.
//! `sema/global_use.rs` knows which functions do: it sees contracts, calls
//! through values, and functions that C calls back. The search here only finds
//! a place to show.

use std::collections::HashSet;

use crate::diagnostics::{CompileError, Span};
use crate::sema::global_use::Uses;
use crate::sema::ir::{TExprKind, TFunction};

use super::closures::{bodies, is_callable};
use super::failures::ATTEMPT;
use super::{error, exprs_of, Threads};

pub(super) fn check(threads: &Threads) -> Result<(), CompileError> {
    let statics = threads.program.statics.iter().filter(|s| s.elem.is_none());
    let variables: HashSet<&str> = statics.map(|s| s.sym.as_str()).collect();
    if variables.is_empty() {
        return Ok(());
    }
    let uses = Uses::of_program(threads.program);
    for entry in &threads.entries {
        for arg in entry.args.iter().filter(|a| is_callable(&a.ty)) {
            let Some(first) = bodies(threads, arg).into_iter().map(|b| b.func).find(|f| !uses.of(&f.key).is_empty()) else { continue };
            let (func, span) = find(threads, first, &uses, &variables);
            let place = if entry.name == ATTEMPT { "in `attempt`" } else { "in another thread" };
            let reached = match func.key == first.key {
                true => format!("'{}' runs {place}", first.name),
                false => format!("'{}' runs {place}, started with '{}'", func.name, first.name),
            };
            let message = format!("{reached}, so it cannot use a variable of the module");
            return Err(error(func, "E0421", span, message,
                "pass the value to the work, or share a `*Mutex<T>` or an `*AtomicInt`; a `const` is fine"));
        }
    }
    Ok(())
}

/// Where the function uses a variable, itself or in a function that it calls.
fn find<'a>(threads: &Threads<'a>, first: &'a TFunction, uses: &Uses, variables: &HashSet<&str>) -> (&'a TFunction, Span) {
    let mut seen: HashSet<&str> = HashSet::new();
    let mut work = vec![first];
    // The last function on the way whose own text does not show the use.
    let mut nearest = first;
    while let Some(func) = work.pop() {
        if uses.of(&func.key).is_empty() || !seen.insert(&func.key) {
            continue;
        }
        nearest = func;
        let mut found = None;
        exprs_of(func, &mut |e| match &e.kind {
            TExprKind::FuncRef { target_sym } if variables.contains(target_sym.as_str()) => {
                found.get_or_insert(e.span);
            }
            TExprKind::FuncRef { target_sym } => work.extend(threads.by_symbol.get(target_sym.as_str())),
            TExprKind::Call { callee_key, .. } => work.extend(threads.functions.get(callee_key.as_str())),
            TExprKind::CallIndirect { callee, .. } => work.extend(threads.targets(&callee.ty)),
            _ => {}
        });
        for contract in func.requires.iter().chain(&func.ensures) {
            crate::prover::walk::each_expr(&contract.expr, &mut |e| {
                if matches!(&e.kind, TExprKind::FuncRef { target_sym } if variables.contains(target_sym.as_str())) {
                    found.get_or_insert(contract.expr.span);
                }
            });
        }
        if let Some(span) = found {
            return (func, span);
        }
    }
    (nearest, nearest.span)
}
