pub mod constants;
pub mod flatten;
pub mod predicates;
pub mod prng;
pub mod strings;
pub mod symbols;

use crate::sema::ir::CheckedProgram;

use self::constants::obfuscate_stmts_constants;
use self::flatten::flatten_function;
use self::prng::Prng;
use self::strings::encrypt_stmts_strings;
use self::symbols::hide_symbols_and_zero_stacks;

#[derive(Debug, Clone, Copy, Default)]
pub struct ProtectConfig {
    pub enabled: bool,
    pub seed: Option<u64>,
}

/// Applies `--safe` v2 compiler-level hardening directly on the verified IR:
/// 1. Control Flow Flattening (shuffled state machine + decoy blocks + opaque predicates)
/// 2. MBA / XOR constant encoding on all integer literals
/// 3. Rolling-XOR encryption of all string literals (decrypted lazily at runtime)
/// 4. Internal symbol hiding (`Lfn_<hex>`) + stack frame zeroing on return
pub fn apply_protection(program: &mut CheckedProgram, config: &ProtectConfig) {
    if !config.enabled {
        return;
    }

    let mut rng = match config.seed {
        Some(s) => Prng::from_seed(s),
        None => Prng::from_entropy(),
    };

    for func in &mut program.functions {
        flatten_function(func, &mut rng);
        obfuscate_stmts_constants(&mut func.body, &mut rng);
        encrypt_stmts_strings(&mut func.body, &mut rng);
    }

    for test_fn in &mut program.tests {
        flatten_function(test_fn, &mut rng);
        obfuscate_stmts_constants(&mut test_fn.body, &mut rng);
        encrypt_stmts_strings(&mut test_fn.body, &mut rng);
    }

    hide_symbols_and_zero_stacks(program, &mut rng);
}
