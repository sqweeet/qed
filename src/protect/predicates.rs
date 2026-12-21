use crate::sema::ir::OpaquePredKind;

use super::prng::Prng;

/// Selects a mathematically proven always-true 64-bit predicate for any integer value.
///
/// All generated predicates hold unconditionally across the entire 64-bit two's complement
/// domain (mod 2^64), even under overflow:
/// - `ConsecutiveEven`: `(x * (x + 1)) & 1 == 0`
/// - `SquareMod4`: `(x * x) & 2 == 0` (since 4 divides 2^64)
/// - `MbaAddIdentity(k)`: `((x | k) + (x & k)) == (x + k)`
pub fn random_opaque_predicate(rng: &mut Prng) -> OpaquePredKind {
    match rng.next_u64() % 3 {
        0 => OpaquePredKind::ConsecutiveEven,
        1 => OpaquePredKind::SquareMod4,
        _ => {
            let k = rng.next_i64() | 1;
            OpaquePredKind::MbaAddIdentity(k)
        }
    }
}
