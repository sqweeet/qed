use std::collections::hash_map::DefaultHasher;
use std::hash::Hasher;

/// Two independently seeded 64-bit hashes.
#[derive(Clone)]
pub(super) struct Hash(DefaultHasher, DefaultHasher);

impl Hash {
    pub fn new() -> Self {
        let mut second = DefaultHasher::new();
        second.write(b"qed");
        Self(DefaultHasher::new(), second)
    }

    /// The length separates neighbouring fields.
    pub fn add(&mut self, bytes: &[u8]) {
        for h in [&mut self.0, &mut self.1] {
            h.write_u64(bytes.len() as u64);
            h.write(bytes);
        }
    }

    pub fn hex(&self) -> String {
        format!("{:016x}{:016x}", self.0.finish(), self.1.finish())
    }
}

/// Finds damage; it does not stop a person who wants to deceive.
pub(super) fn checksum(name: &str, content: &[u8]) -> u64 {
    let mut hash = DefaultHasher::new();
    hash.write_u64(name.len() as u64);
    hash.write(name.as_bytes());
    hash.write(content);
    hash.finish()
}
