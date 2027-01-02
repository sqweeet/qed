//! `attempt` gives up work in the middle (`E0423`): the frames of the work just
//! disappear, and nothing that it owns is freed. The other checks see to it
//! that nobody else can reach what it was changing: like a thread, the work gets
//! only what it owns, and no variables of a module. What is left here are the
//! frames of C functions, which nobody may skip.

use crate::diagnostics::CompileError;
use crate::sema::border::Border;
use crate::sema::global_use::thread_module;

use super::{error, Threads};

pub(super) const ATTEMPT: &str = "attempt";

pub(super) fn check(threads: &Threads) -> Result<(), CompileError> {
    let mut entries = threads.entries.iter().filter(|entry| entry.name == ATTEMPT).peekable();
    if entries.peek().is_none() {
        return Ok(());
    }
    // The C code of `std` calls functions only for `std/thread`, which knows of
    // `attempt`. Without any other C code a pointer that became a `ptr` tells nobody.
    let program = threads.program;
    if !program.has_own_c {
        return Ok(());
    }
    let trusted = thread_module(program);
    let border = Border::of_program(program, trusted);
    let Some(entry) = entries.next().filter(|_| border.calls_back()) else { return Ok(()) };
    let example = border.giver(program, trusted).map(|name| format!(", as '{name}' does")).unwrap_or_default();
    let message = format!("a program with `attempt` cannot give functions to C{example}: a failure would skip the C code that called them");
    Err(error(entry.func, "E0423", entry.span, message, "run the C code without a callback, or let a failure end the program"))
}
