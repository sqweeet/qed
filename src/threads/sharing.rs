//! Threads that run at the same time only read what they share (`E0422`), and
//! no thread returns memory that it only borrowed.

use crate::diagnostics::CompileError;

use super::borrowed::Borrows;
use super::{error, Threads};

pub(super) fn check(threads: &Threads) -> Result<(), CompileError> {
    let mut borrows = Borrows::new(threads);
    for entry in &threads.entries {
        let (body, parallel) = match entry.name.as_str() {
            "parallel_for" | "parallel_map" => (2, true),
            "spawn" => (0, false),
            _ => continue,
        };
        for func in threads.given(&entry.args[body]) {
            let mut marked = vec![false; func.params.len()];
            marked[0] = true;
            let found = borrows.uses(func, &marked);
            if let (true, Some(change)) = (parallel, &found.change) {
                let message = format!(
                    "'{}' {} what the threads of '{}' share, so two of them could do it at once",
                    change.func.name, change.what, entry.name
                );
                return Err(error(change.func, "E0422", change.span, message,
                    "return the results from `parallel_map`, or share a `*Mutex<T>`, a `*Channel<T>` or an `*AtomicInt`"));
            }
            if let (Some(span), true) = (found.result, entry.name != "parallel_for") {
                let message = format!("'{}' returns a part of its argument, which ends with the thread", func.name);
                return Err(error(func, "E0422", span, message, "return a copy, for example with `.clone()`"));
            }
        }
    }
    Ok(())
}
