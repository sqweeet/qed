mod checks;
mod effects;
mod enums;
mod hash;
pub mod linear;
mod prepare;
mod puns;
pub mod report;
pub mod solver;
mod symbolic;
pub(crate) mod walk;

use crate::diagnostics::CompileError;
use crate::sema::ir::CheckedProgram;

use effects::World;
use solver::Solver;

pub(crate) use puns::conversions;
pub use report::{ObligationStatus, ProofObligation, TestCase, VerificationReport};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyMode {
    Hybrid,
    Strict,
}

pub fn verify_program(
    program: &mut CheckedProgram,
    mode: VerifyMode,
) -> Result<VerificationReport, CompileError> {
    let CheckedProgram { functions, tests, struct_layouts, func_registry, enum_tags, statics, .. } = program;
    functions.iter_mut().for_each(|func| prepare::keep_entry_values(func, struct_layouts));
    let mut world = World::new(func_registry, struct_layouts, enum_tags, functions, tests);
    world.statics = statics.iter().map(|data| (data.sym.as_str(), data.values.len())).collect();
    world.enums.find_sources(func_registry, functions, tests, mode == VerifyMode::Hybrid);
    for func in functions.iter_mut().chain(tests.iter_mut()) {
        prepare::order_stores(func, &world);
    }

    let mut solver = Solver::default();
    let summaries = symbolic::compute_summaries(functions, &world, &mut solver);
    let mut report = VerificationReport::new();
    let mut checks = Vec::with_capacity(functions.len() + tests.len());
    for func in functions.iter().chain(tests.iter()) {
        checks.push(symbolic::verify_function(func, &world, &summaries, mode, &mut solver, &mut report)?);
    }

    for (func, checks) in functions.iter_mut().chain(tests).zip(checks) {
        checks.apply(&mut func.body, &func.ensures, func_registry, &func.file);
    }
    Ok(report)
}
