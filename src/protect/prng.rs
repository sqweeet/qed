use std::collections::HashSet;
use std::time::{SystemTime, UNIX_EPOCH};

/// Fast deterministic XorShift64* PRNG for obfuscation passes.
pub struct Prng {
    state: u64,
}

impl Prng {
    pub fn from_seed(seed: u64) -> Self {
        let s = if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        };
        let mut p = Self { state: s };
        // Warm up
        let _ = p.next_u64();
        let _ = p.next_u64();
        p
    }

    pub fn from_entropy() -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos() as u64)
            .unwrap_or(0xCAFE_BABE_DEAD_BEEF);
        let pid = std::process::id() as u64;
        Self::from_seed(nanos ^ pid.wrapping_mul(0x517C_C1B7_2722_0A95))
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub fn next_i64(&mut self) -> i64 {
        self.next_u64() as i64
    }

    /// Generates a non-zero random 32-bit state ID not already in `used`.
    pub fn unique_state_id(&mut self, used: &mut HashSet<i64>) -> i64 {
        loop {
            let v = ((self.next_u64() & 0x7FFF_FFFF) as i64) | 0x0010_0001;
            if used.insert(v) {
                return v;
            }
        }
    }

    pub fn shuffle<T>(&mut self, slice: &mut [T]) {
        if slice.len() <= 1 {
            return;
        }
        for i in (1..slice.len()).rev() {
            let j = (self.next_u64() as usize) % (i + 1);
            slice.swap(i, j);
        }
    }
}
