pub mod dce;
pub mod fold;
pub mod peephole;

use crate::sema::ir::CheckedProgram;

#[derive(Debug, Clone, Copy)]
pub struct OptConfig {
    pub enabled: bool,
}

impl Default for OptConfig {
    fn default() -> Self {
        Self { enabled: true }
    }
}

/// Runs IR-level optimization passes (constant folding, algebraic simplification, DCE).
pub fn optimize_program(program: &mut CheckedProgram, config: &OptConfig) {
    if !config.enabled {
        return;
    }
    for func in &mut program.functions {
        fold::fold_stmts(&mut func.body);
        dce::eliminate_dead_code(&mut func.body);
    }
    for tfn in &mut program.tests {
        fold::fold_stmts(&mut tfn.body);
        dce::eliminate_dead_code(&mut tfn.body);
    }
}
