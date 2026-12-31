//! Ownership and borrow checking, and the drops that follow from it.
//!
//! - `value`: what is known about one pointer: owner, borrows, validity
//! - `state`: these facts for all slots at one program point, and their join
//! - `types`: what a type owns; `drops`: shared destructors; `deep`: those of types that contain each other
//! - `part`: borrows that stay inside one part of an object
//! - `summary`: what a call does to its arguments; `release`: memory it frees
//! - `writes`: fields that a call may write
//! - `back`: plain fields that only lead to the front of a chain, as `prev`
//! - `literals`: arrays of literals that a call only reads
//! - `callgraph`: the order of the analysis, callees first
//! - `globals`: variables of modules, as parameters of the functions using them
//! - `analyzer`: checks and lowers one function

mod analyzer;
mod back;
mod build;
mod callgraph;
mod deep;
mod drops;
mod freed;
mod globals;
mod links;
mod literals;
mod ownerless;
mod part;
mod plain;
mod release;
mod spot;
mod state;
mod summary;
mod types;
mod value;
mod walk;
mod writes;

use std::cell::RefCell;
use std::collections::HashMap;

use crate::diagnostics::CompileError;
use crate::sema::ir::{CheckedProgram, TFunction};

use analyzer::{analyze_function, Context, Outcome, Plan};
use summary::Summary;

#[derive(Debug, Clone, Copy, Default)]
pub struct MemoryConfig {
    /// When true (e.g. under `--safe`), securely zeroes heap slices, structs,
    /// and arena chunks before calling libc `free`.
    pub zeroize: bool,
}

/// A plain pointer is freed or gets an owner here. The compiler takes the word
/// of the program that nothing uses another pointer to the object later.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct UncheckedFree {
    pub file: String,
    pub line: usize,
    pub start: usize,
    /// The expression in the source, unless it is a call or the like.
    pub pointer: Option<String>,
    pub function: String,
    /// Freed by `free`, or else by the new owner.
    pub freed: bool,
}

/// Verifies memory safety (use after free or move `E0406`, double free `E0407`,
/// arena escape `E0408`, changing an iterated container `E0410`) and lowers
/// drops, `defer`, `move`, and `arena` blocks into explicit IR. The result has the
/// places that it could not check.
pub fn analyze_and_lower(
    program: &mut CheckedProgram,
    cfg: &MemoryConfig,
) -> Result<Vec<UncheckedFree>, CompileError> {
    let globals = globals::Globals::open(program)?;
    let unchecked = analyze_program(program, cfg)?;
    globals.close(program);
    Ok(unchecked)
}

fn analyze_program(program: &mut CheckedProgram, cfg: &MemoryConfig) -> Result<Vec<UncheckedFree>, CompileError> {
    let layouts = program.struct_layouts.clone();
    let types = types::Types::new(&layouts);
    types.note_casts(program);
    let (order, taken) = callgraph::call_order(program);
    let bodies = callgraph::Bodies::new(program);
    let indirect = summary::IndirectCalls::new(program, &taken);
    let writes = writes::Writes::new(program, &order);
    let back = back::BackFields::new(program, &types, &writes, &taken);
    let mut plans = vec![Plan::default(); program.functions.len()];
    loop {
        let ctx = Context {
            types: &types,
            registry: &program.func_registry,
            indirect: &indirect,
            arrays: &program.raw_arrays,
            glue: RefCell::new(drops::DropGlue::new(cfg.zeroize)),
            zeroize: cfg.zeroize,
            literals: Default::default(),
            bodies: &bodies,
            writes: &writes,
            back: &back,
        };
        let mut summaries: HashMap<String, Summary> = HashMap::new();
        let mut done: Vec<Option<Outcome>> = (0..program.functions.len()).map(|_| None).collect();
        let result = order.iter().try_for_each(|(group, recursive)| {
            analyze_group(&ctx, program, group, *recursive, &mut plans, &mut summaries, &mut done)
        });
        // A string returned through a function value has one kind of owner,
        // so functions with one signature agree on it. An error may only show
        // that they do not agree yet.
        let disagree = indirect.str_disagreements(&summaries);
        let mut changed = false;
        for (plan, func) in plans.iter_mut().zip(&program.functions) {
            changed |= disagree.contains(&func.key) && !plan.returns_owned_str;
            plan.returns_owned_str |= disagree.contains(&func.key);
        }
        if changed {
            continue;
        }
        result?;

        let mut tests = Vec::with_capacity(program.tests.len());
        for test in &program.tests {
            let result = analyze_function(&ctx, test, &summaries, &mut Plan::default());
            tests.push(result.map_err(|(error, _)| error)?);
        }
        // Every instance of a generic function has the same places.
        let mut unchecked: Vec<UncheckedFree> =
            done.iter().flatten().chain(&tests).flat_map(|outcome| outcome.unchecked.iter().cloned()).collect();
        unchecked.sort();
        unchecked.dedup_by(|a, b| (&a.file, a.start) == (&b.file, b.start));
        let helpers = ctx.glue.into_inner().finish();
        let literals = ctx.literals.into_inner().finish();
        for (func, outcome) in program.functions.iter_mut().zip(done) {
            install(func, outcome.expect("every function is in one group"));
        }
        for (test, outcome) in program.tests.iter_mut().zip(tests) {
            install(test, outcome);
        }
        program.functions.extend(helpers);
        program.statics.extend(literals);
        return Ok(unchecked);
    }
}

/// Analyzes functions that call each other until their summaries are stable.
/// Errors count only then: early summaries promise too little.
fn analyze_group(
    ctx: &Context,
    program: &CheckedProgram,
    group: &[usize],
    recursive: bool,
    plans: &mut [Plan],
    summaries: &mut HashMap<String, Summary>,
    done: &mut [Option<Outcome>],
) -> Result<(), CompileError> {
    if recursive {
        for &index in group {
            let func = &program.functions[index];
            summaries.insert(func.key.clone(), Summary::bottom(func));
        }
    }
    for round in 0.. {
        let mut stable = true;
        let mut first_error = None;
        for &index in group {
            let func = &program.functions[index];
            let (summary, outcome) = match analyze_function(ctx, func, summaries, &mut plans[index]) {
                Ok(outcome) => (outcome.summary.clone(), Some(outcome)),
                Err((error, summary)) => {
                    first_error.get_or_insert(error);
                    (summary, None)
                }
            };
            done[index] = outcome;
            if recursive {
                let mut merged = summaries[&func.key].clone();
                merged.merge(&summary);
                // Early rounds mix up owners that are not known yet.
                if summary.result.owns == value::Owns::Yes && round < 8 {
                    merged.result = summary.result.clone();
                }
                stable &= merged == summaries[&func.key];
                summaries.insert(func.key.clone(), merged);
            } else {
                summaries.insert(func.key.clone(), summary);
            }
        }
        if stable {
            return match first_error {
                Some(error) => Err(error),
                None => Ok(()),
            };
        }
    }
    unreachable!("summaries only grow")
}

fn install(func: &mut TFunction, outcome: Outcome) {
    func.body = outcome.body;
    func.slot_names = outcome.slots.names;
    func.slot_types = outcome.slots.types;
}
