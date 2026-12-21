pub mod linear;
pub mod report;
pub mod solver;
pub mod symbolic;

use crate::diagnostics::CompileError;
use crate::sema::ir::CheckedProgram;

pub use report::{ObligationStatus, ProofObligation, VerificationReport};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyMode {
    Hybrid,
    Strict,
}

pub fn verify_program(
    program: &mut CheckedProgram,
    mode: VerifyMode,
) -> Result<VerificationReport, CompileError> {
    let registry = program.func_registry.clone();
    let mut report = VerificationReport::new();

    for func in &mut program.functions {
        symbolic::verify_function(func, &registry, mode, &mut report)?;
    }
    for test_fn in &mut program.tests {
        symbolic::verify_function(test_fn, &registry, mode, &mut report)?;
    }

    Ok(report)
}
