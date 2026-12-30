mod checks;
mod effects;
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
pub(crate) mod walk;

use crate::diagnostics::CompileError;
use crate::sema::ir::{CheckedProgram, TFunction};

use checks::Checks;
use effects::World;
use solver::Solver;

pub(crate) use puns::conversions;
pub use report::{ObligationStatus, ProofObligation, TestCase, VerificationReport};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyMode {
    Hybrid,
    Strict,
}

/// `keep_checks` leaves every check in the program, also the proven ones.
pub fn verify_program(
    program: &mut CheckedProgram,
    mode: VerifyMode,
    keep_checks: bool,
) -> Result<VerificationReport, CompileError> {
    let CheckedProgram { functions, tests, struct_layouts, func_registry, enum_tags, statics, .. } = program;
    functions.iter_mut().for_each(|func| prepare::keep_entry_values(func, struct_layouts));
    library::claim_closure_calls(functions, tests);
    let mut world = World::new(func_registry, struct_layouts, enum_tags, functions, tests);
    world.statics = statics.iter().map(|data| (data.sym.as_str(), data.values.len())).collect();
    world.enums.find_sources(func_registry, functions, tests, mode == VerifyMode::Hybrid);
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
    for func in functions.iter().chain(tests.iter()) {
        let verify = |solver: &mut Solver| {
            let mut found = VerificationReport::new();
            let checks = symbolic::verify_function(func, &world, &summaries, &bodies, mode, solver, &mut found);
            (checks, found)
        };
        let mut best = verify(&mut solver);
        if best.0.is_err() || best.1.runtime_count() > 0 {
            // What the whole program knows about its fields takes time to find.
            if *natural.get_or_insert_with(|| world.find_natural(&all, statics, &summaries, &mut solver)) {
                best = verify(&mut solver);
            }
        }
        checks.push(best.0?);
        report.obligations.append(&mut best.1.obligations);
        report.raw_accesses.extend(best.1.raw_accesses);
    }

    for (func, checks) in functions.iter_mut().chain(tests).zip(checks) {
        let checks = if keep_checks { Checks::default() } else { checks };
        checks.apply(&mut func.body, &func.ensures, func_registry, &func.file);
    }
    Ok(report)
}
