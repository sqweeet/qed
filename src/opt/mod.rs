mod bool_slice;
mod bounds;
pub mod copyprop;
mod cse;
pub mod dce;
pub mod fold;
pub mod inline;
mod licm;
pub mod peephole;
mod promote;
pub mod regalloc;
pub mod tco;
mod thread;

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
/// 5. Promote local fields and hoist invariant arithmetic out of loops
/// 6. Reuse local integer computations and previously checked slice indices
pub fn optimize_program(program: &mut CheckedProgram, config: &OptConfig) {
    if !config.enabled {
        return;
    }

    // Round 1: simplify & lower tail recursion before measuring inline sizes
    simplify(program);

    // Round 2: the inliner checks the ABI of each caller and callee separately.
    inline::inline_functions(program);

    // Round 3: propagate constants/copies exposed by inlining & TCO, fold again, and clean up
    for func in program.functions.iter_mut().chain(&mut program.tests) {
        let scalar = !func.involves_value_aggregate(&program.struct_layouts);
        let rounds = if func.is_test { 1 } else { 2 };
        for _ in 0..rounds {
            if scalar {
                copyprop::propagate_and_eliminate_dead_stores(func);
            }
            fold::fold_stmts(&mut func.body);
            dce::eliminate_dead_code(&mut func.body);
        }
        if scalar {
            promote::promote_fields(func);
            licm::hoist_invariants(func);
            bool_slice::shrink_private_buffers(func);
        }
        cse::eliminate(func);
        bounds::reuse_checks(&mut func.body);
    }
}

/// Passes worth running before the C compiler, which repeats the others
/// better. It cannot know that a tail call must not grow the stack, and it
/// vectorizes more loops when index arithmetic is already outside of them.
pub fn optimize_for_c(program: &mut CheckedProgram) {
    simplify(program);
    for func in program.functions.iter_mut().chain(&mut program.tests) {
        if !func.involves_value_aggregate(&program.struct_layouts) {
            licm::hoist_invariants(func);
        }
    }
}

fn simplify(program: &mut CheckedProgram) {
    for func in &mut program.functions {
        fold::fold_stmts(&mut func.body);
        dce::eliminate_dead_code(&mut func.body);
        tco::eliminate_tail_recursion(func);
    }
    for tfn in &mut program.tests {
        fold::fold_stmts(&mut tfn.body);
        dce::eliminate_dead_code(&mut tfn.body);
    }
}
