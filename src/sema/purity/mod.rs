//! `requires`, `ensures`, `invariant` and `prove` may not change anything.
//!
//! A proven contract does not run, one that is left runs once, and a loop runs
//! its invariant again and again. All of them must leave the same program
//! behind, and the prover and the memory check rely on that: neither follows
//! what a contract changes. So this check runs before both and refuses every
//! contract that, through any calls, writes to memory it did not create, frees
//! it or gives it away, prints, or calls C code that is not known to only read
//! (`E0411`).
//!
//! Every contract in the program is a start of its own, with all its variables
//! as memory from outside. The contracts of a function that a contract calls
//! are therefore checked too, whatever the depth. `assert` is a statement that
//! always runs, so it is not one of them.
use crate::diagnostics::{CompileError, Span};
use crate::prover::walk::{contracts, each_stmt};
use crate::syntax::loader::Program;

use super::ir::{CheckedProgram, TContract, TExpr, TStmt};

mod calls;
mod eval;
mod foreign;
mod owner;
mod program;
mod stmt;
mod unknown;
mod value;

pub(super) fn check(program: &Program, checked: &CheckedProgram) -> Result<(), CompileError> {
    let index = program::Index::new(program, checked);
    let mut errors = Vec::new();
    let mut look = |kind: &str, file: &str, source: &str, of: &str, expr: &TExpr, span: Span| {
        if let Some(effect) = eval::find_effect(&index, file, expr) {
            errors.push(describe(kind, file, source, of, span, &effect));
        }
    };
    for f in checked.functions.iter().chain(&checked.tests) {
        let of = f.test_title.as_ref().unwrap_or(&f.name);
        let mut each = |kind: &str, list: &[TContract]| {
            list.iter().for_each(|c| look(kind, &f.file, &f.source, of, &c.expr, c.span));
        };
        each("requires", &f.requires);
        each("ensures", &f.ensures);
        each_stmt(&f.body, &mut |stmt| match stmt {
            TStmt::Prove { cond, span, .. } => look("prove", &f.file, &f.source, of, cond, *span),
            TStmt::While { .. } | TStmt::For { .. } => {
                contracts(stmt).iter().for_each(|c| look("invariant", &f.file, &f.source, of, &c.expr, c.span));
            }
            _ => {}
        });
    }
    let mut foreign: Vec<_> = checked.func_registry.iter().filter(|(_, f)| f.is_extern).collect();
    foreign.sort_by_key(|(key, _)| key.as_str());
    for (key, f) in foreign {
        let module = key.split_once("::").and_then(|(m, _)| m.strip_prefix('m')?.parse::<usize>().ok());
        let Some(module) = module.and_then(|at| program.modules.get(at)) else { continue };
        for (kind, list) in [("requires", &f.requires), ("ensures", &f.ensures)] {
            for c in list {
                look(kind, &module.display_name, &module.source, &f.display_name, &c.expr, c.span);
            }
        }
    }
    CompileError::all(errors).map_or(Ok(()), Err)
}

fn describe(kind: &str, file: &str, source: &str, of: &str, span: Span, effect: &eval::Effect) -> CompileError {
    let start = format!("the '{kind}' in '{of}' has a side effect: ");
    let what = &effect.what;
    let message = match effect.path.as_slice() {
        [] => format!("{start}it {what}"),
        [path @ .., last] => {
            let mut through = String::new();
            if !path.is_empty() {
                let names: Vec<String> = path.iter().map(|name| format!("'{name}'")).collect();
                through = format!(", called through {}", names.join(" and "));
            }
            format!("{start}'{last}' {what} at {}:{}{through}", effect.file, effect.line)
        }
    };
    CompileError::with_span("E0411", file, source, span, message).with_hint(match kind {
        "requires" => "let the caller do it: `let ok = pay(a, 5);`, and pass or require its result",
        "ensures" => "do it in the body and use its result, or call it there with `assert(...)`, which always runs",
        _ => {
            "call it first and use its result: `let ok = pay(a, 5); prove(ok);`. \
             `assert(...)` always runs and may have effects"
        }
    })
}
