//! Variables of a module belong to the main thread (`E0421`): no function that
//! another thread may run reads or changes them, however it gets there.

use std::collections::HashSet;

use crate::diagnostics::CompileError;
use crate::sema::ir::{TExprKind, TFunction};
use crate::syntax::ast::Type;

use super::{error, exprs_of, module, Threads};

pub(super) fn check(threads: &Threads) -> Result<(), CompileError> {
    let statics = threads.program.statics.iter().filter(|s| s.elem.is_none());
    let variables: HashSet<&str> = statics.map(|s| s.sym.as_str()).collect();
    if variables.is_empty() {
        return Ok(());
    }
    let mut seen: HashSet<&str> = HashSet::new();
    // Each function with the one that the thread started with.
    let mut work: Vec<(&TFunction, &TFunction)> = Vec::new();
    for entry in &threads.entries {
        for arg in entry.args.iter().filter(|a| matches!(a.ty, Type::Fn { .. })) {
            work.extend(threads.given(arg).into_iter().map(|f| (f, f)));
        }
    }
    while let Some((func, first)) = work.pop() {
        if !seen.insert(&func.key) {
            continue;
        }
        let mut found = None;
        exprs_of(func, &mut |e| match &e.kind {
            TExprKind::FuncRef { target_sym } if variables.contains(target_sym.as_str()) => {
                found.get_or_insert(e.span);
            }
            TExprKind::Call { callee_key, .. } => {
                work.extend(threads.functions.get(callee_key.as_str()).map(|f| (*f, first)));
            }
            // What the program gives to `std/thread` is on the list already.
            TExprKind::CallIndirect { callee, .. } if module(&func.key) != threads.home => {
                work.extend(threads.targets(&callee.ty).iter().map(|f| (*f, first)));
            }
            _ => {}
        });
        if let Some(span) = found {
            let reached = match func.key == first.key {
                true => format!("'{}' runs in another thread", first.name),
                false => format!("'{}' runs in another thread, started with '{}'", func.name, first.name),
            };
            let message = format!("{reached}, so it cannot use a variable of the module");
            return Err(error(func, "E0421", span, message,
                "pass the value to the thread, or share a `*Mutex<T>` or an `*AtomicInt`; a `const` is fine"));
        }
    }
    Ok(())
}
