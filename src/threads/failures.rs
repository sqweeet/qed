//! `attempt` gives up work in the middle (`E0423`): the frames of the work just
//! disappear, and nothing that it owns is freed. The other checks see to it
//! that nobody else can reach what it was changing: like a thread, the work gets
//! only what it owns, and no variables of a module. What is left here are the
//! frames of C functions, which nobody may skip.

use crate::diagnostics::CompileError;
use crate::sema::global_use::calls_back;

use super::{error, Threads};

pub(super) const ATTEMPT: &str = "attempt";

pub(super) fn check(threads: &Threads) -> Result<(), CompileError> {
    for entry in threads.entries.iter().filter(|entry| entry.name == ATTEMPT) {
        if let Some(name) = calls_back(threads.program) {
            let how = if name.is_empty() { "as an object behind a `ptr` does".to_string() } else { format!("as '{name}' does") };
            let message = format!("a program with `attempt` cannot give functions to C, {how}: a failure would skip the C code that called them");
            return Err(error(entry.func, "E0423", entry.span, message, "run the C code without a callback, or let a failure end the program"));
        }
    }
    Ok(())
}
