mod analyzer;
mod state;
mod summary;

use crate::diagnostics::CompileError;
use crate::sema::ir::CheckedProgram;

#[derive(Debug, Clone, Copy, Default)]
pub struct MemoryConfig {
    /// When true (e.g. under `--safe`), securely zeroes heap slices, structs,
    /// and arena chunks before calling libc `free`.
    pub zeroize: bool,
}

/// Verifies memory safety (Use-After-Free / Use-After-Move `E0406`, Double-Free `E0407`,
/// Arena Escape `E0408`) and lowers deterministic RAII drops, `defer` statements,
/// `move` expressions, and `arena` bump-allocator blocks into explicit IR.
pub fn analyze_and_lower(
    program: &mut CheckedProgram,
    cfg: &MemoryConfig,
) -> Result<(), CompileError> {
    let summaries = summary::compute_summaries(program);
    let layouts = program.struct_layouts.clone();

    for func in &mut program.functions {
        analyzer::analyze_function(func, &summaries, &layouts, cfg)?;
    }
    for tfn in &mut program.tests {
        analyzer::analyze_function(tfn, &summaries, &layouts, cfg)?;
    }
    Ok(())
}
