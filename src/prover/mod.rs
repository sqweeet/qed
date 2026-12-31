mod checks;
mod contracts;
mod effects;
mod empty;
mod enums;
mod fields;
mod foreign;
mod hash;
mod library;
pub mod linear;
mod prepare;
mod puns;
mod replay;
pub mod report;
pub mod solver;
mod symbolic;
mod trusted;
pub(crate) mod walk;

use crate::diagnostics::CompileError;
use crate::sema::ir::{CheckedProgram, TFunction, TStmt};

use checks::Checks;
use contracts::Contracts;
use effects::World;
use empty::{Empty, Guards};
use solver::Solver;
use walk::each_stmt;

pub(crate) use puns::conversions;
pub use report::{ObligationStatus, ProofObligation, TestCase, VerificationReport};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyMode {
    Hybrid,
    Strict,
}

fn has_loop(body: &[TStmt]) -> bool {
    let mut found = false;
    each_stmt(body, &mut |stmt| found |= matches!(stmt, TStmt::While { .. } | TStmt::For { .. }));
    found
}

/// `keep_checks` leaves every check in the program, also the proven ones.
pub fn verify_program(
    program: &mut CheckedProgram,
    mode: VerifyMode,
    keep_checks: bool,
) -> Result<VerificationReport, CompileError> {
    verify(program, mode, keep_checks, None).1
}

/// A function and what is known at a line of it.
pub type Facts = (String, Vec<String>);

/// What is known in front of a line, also if the program has an error. None if
/// no statement starts there.
pub fn facts_at(program: &mut CheckedProgram, file: &str, line: usize) -> Option<Vec<Facts>> {
    let here = |func: &TFunction| func.file == file && symbolic::has_statement(func, line);
    if !program.functions.iter().chain(&program.tests).any(here) {
        return None;
    }
    Some(verify(program, VerifyMode::Hybrid, false, Some((file.to_string(), line))).0)
}

fn verify(
    program: &mut CheckedProgram,
    mode: VerifyMode,
    keep_checks: bool,
    asked: Option<(String, usize)>,
) -> (Vec<Facts>, Result<VerificationReport, CompileError>) {
    let CheckedProgram { functions, tests, struct_layouts, func_registry, enum_tags, statics, .. } = program;
    functions.iter_mut().for_each(|func| prepare::keep_entry_values(func, struct_layouts));
    library::claim_closure_calls(functions, tests);
    let unwraps = library::find_unwraps(functions);
    let mut world = World::new(func_registry, struct_layouts, enum_tags, functions, tests);
    world.statics = statics.iter().map(|data| (data.sym.as_str(), data.values.len())).collect();
    world.enums.find_sources(&world.border, world.registry, functions, tests, mode == VerifyMode::Hybrid);
    world.empty = Empty::find(&world, functions, tests);
    for func in functions.iter_mut().chain(tests.iter_mut()) {
        prepare::order_stores(func, &world);
    }

    let mut solver = Solver::default();
    let summaries = symbolic::compute_summaries(functions, &world, &mut solver);
    let bodies = functions.iter().chain(tests.iter()).map(|func| (func.sym_name.as_str(), func)).collect();
    let all: Vec<&TFunction> = functions.iter().chain(tests.iter()).collect();
    let mut natural = None;
    let mut report = VerificationReport::new();
    let mut checks = Vec::with_capacity(functions.len() + tests.len());
    let mut facts = Vec::new();
    let mut spare = symbolic::SPARE;
    for func in functions.iter().chain(tests.iter()) {
        let skip = asked.as_ref().is_some_and(|(file, line)| func.file != *file || !symbolic::has_statement(func, *line));
        if skip {
            checks.push(Checks::default());
            continue;
        }
        let verify = |work: usize, solver: &mut Solver| {
            let mut found = VerificationReport::new();
            found.asked = asked.clone();
            let checks = symbolic::verify_function(func, &world, &summaries, &bodies, mode, work, solver, &mut found);
            (checks, found)
        };
        let open = |(checks, found): &(Result<_, _>, VerificationReport)| checks.is_err() || found.open_count() > (0, 0);
        let mut best = verify(0, &mut solver);
        if open(&best) {
            // What the whole program knows about its fields takes time to find.
            if *natural.get_or_insert_with(|| world.find_natural(&all, statics, &summaries, &mut solver)) {
                best = verify(0, &mut solver);
            }
        }
        if open(&best) && has_loop(&func.body) {
            // So does the search for invariants that nobody wrote.
            let asks = best.0.is_err() || asked.is_some() || mode == VerifyMode::Strict || best.1.leaves_a_claim();
            let work = if asks { symbolic::WORK } else { spare.clamp(symbolic::QUICK, symbolic::WORK) };
            let before = solver.left();
            let next = verify(work, &mut solver);
            if !asks {
                spare = spare.saturating_sub(before.saturating_sub(solver.left()));
            }
            let better = match (&best.0, &next.0) {
                // Of two errors, the one that knows more names what is missing.
                (Err(_), _) => true,
                (Ok(_), Ok(_)) => next.1.open_count() < best.1.open_count(),
                _ => false,
            };
            // An answer has to tell all that is known.
            if better || asked.is_some() {
                best = next;
            }
        }
        facts.append(&mut best.1.facts);
        match best.0 {
            Ok(kept) => checks.push(kept),
            Err(_) if asked.is_some() => checks.push(Checks::default()),
            Err(error) => return (facts, Err(error)),
        }
        report.obligations.append(&mut best.1.obligations);
        report.obligations.append(&mut library::unwraps_of(func, &unwraps));
        report.raw_accesses.extend(best.1.raw_accesses);
    }

    let empty = std::mem::take(&mut world.empty);
    let mut contracts = Contracts::new(func_registry);
    let mut guards = Guards::default();
    for (func, checks) in functions.iter_mut().chain(tests).zip(checks) {
        let checks = if keep_checks { Checks::default() } else { checks };
        contracts.file.clone_from(&func.file);
        checks.apply(&mut func.body, &func.ensures, &mut contracts);
        empty.apply(func, &checks, &mut guards);
    }
    contracts.made.iter_mut().for_each(|func| empty.apply(func, &Checks::default(), &mut guards));
    functions.append(&mut contracts.made);
    guards.add_to(func_registry, functions);
    (facts, Ok(report))
}
