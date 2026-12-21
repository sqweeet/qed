pub mod copyprop;
pub mod dce;
pub mod fold;
pub mod inline;
pub mod peephole;
pub mod regalloc;
pub mod tco;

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

/// Runs the full IR-level optimization pipeline:
/// 1. Constant folding, algebraic simplification, and DCE
/// 2. Tail-recursion & associative accumulator-recursion elimination (TCO)
/// 3. Small non-recursive function inlining (bottom-up, 2 rounds)
/// 4. Control-flow-aware constant/copy propagation & dead local store elimination
/// 5. Second round of folding, DCE, and copy propagation to clean up after inlining/TCO
pub fn optimize_program(program: &mut CheckedProgram, config: &OptConfig) {
    if !config.enabled {
        return;
    }

    // Round 1: simplify & lower tail recursion before measuring inline sizes
    for func in &mut program.functions {
        fold::fold_stmts(&mut func.body);
        dce::eliminate_dead_code(&mut func.body);
        tco::eliminate_tail_recursion(func);
    }
    for tfn in &mut program.tests {
        fold::fold_stmts(&mut tfn.body);
        dce::eliminate_dead_code(&mut tfn.body);
    }

    // Round 2: inline small non-recursive helpers
    inline::inline_functions(program);

    // Round 3: propagate constants/copies exposed by inlining & TCO, fold again, and clean up
    for func in &mut program.functions {
        copyprop::propagate_and_eliminate_dead_stores(func);
        fold::fold_stmts(&mut func.body);
        dce::eliminate_dead_code(&mut func.body);
        copyprop::propagate_and_eliminate_dead_stores(func);
        fold::fold_stmts(&mut func.body);
        dce::eliminate_dead_code(&mut func.body);
    }
    for tfn in &mut program.tests {
        copyprop::propagate_and_eliminate_dead_stores(tfn);
        fold::fold_stmts(&mut tfn.body);
        dce::eliminate_dead_code(&mut tfn.body);
    }
}
