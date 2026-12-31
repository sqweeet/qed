//! Which pointers cannot be freed by a release through another one.
//!
//! Every object has at most one owner and never owns itself, not even through
//! others: to put an object below one of its own parts, a program has to take
//! it out of its place first, which ends every borrow of it and of its parts.
//! So what a statement frees through `c.next` lies strictly below `c`, and `c`
//! stays valid. The same holds for `prev` after `prev = c; c = c.next;`.

use std::collections::BTreeSet;

/// What an assignment gives to a variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Given {
    Null,
    /// The same pointer as in this slot.
    Copy(usize),
    /// Read from the object of this slot through `own` fields only.
    Below(usize),
    Other,
}

/// Facts about pairs of slots at one program point.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct Above {
    nulls: BTreeSet<usize>,
    /// `(p, c)`: the object of `p` is not strictly below the one of `c`. It may
    /// be the same.
    pairs: BTreeSet<(usize, usize)>,
}

impl Above {
    /// Does `p` survive a release of anything that the object of `c` owns?
    pub fn survives(&self, p: usize, c: usize) -> bool {
        p == c || self.nulls.contains(&p) || self.nulls.contains(&c) || self.pairs.contains(&(p, c))
    }

    pub fn forget(&mut self, slot: usize) {
        self.nulls.remove(&slot);
        self.pairs.retain(|(p, c)| *p != slot && *c != slot);
    }

    /// Only the first `len` slots are left.
    pub fn truncate(&mut self, len: usize) {
        self.nulls.retain(|slot| *slot < len);
        self.pairs.retain(|(p, c)| *p < len && *c < len);
    }

    /// The facts after `slot` got this value.
    pub fn assigned(&self, slot: usize, given: Given) -> Above {
        let mut after = self.clone();
        after.forget(slot);
        let others = |from: usize| self.slots().into_iter().chain([from]).filter(move |other| *other != slot);
        match given {
            Given::Null => {
                after.nulls.insert(slot);
            }
            Given::Copy(from) if from == slot => return self.clone(),
            Given::Copy(from) if self.nulls.contains(&from) => {
                after.nulls.insert(slot);
            }
            Given::Copy(from) => {
                after.pairs.extend(others(from).filter(|p| self.survives(*p, from)).map(|p| (p, slot)));
                after.pairs.extend(others(from).filter(|c| self.survives(from, *c)).map(|c| (slot, c)));
            }
            Given::Below(from) => {
                after.pairs.extend(others(from).filter(|p| self.survives(*p, from)).map(|p| (p, slot)));
            }
            Given::Other => {}
        }
        after
    }

    /// Keeps what holds on both paths.
    pub fn join(&mut self, other: &Above) {
        if self == other {
            return;
        }
        let slots: BTreeSet<usize> = self.slots().union(&other.slots()).copied().collect();
        let nulls = self.nulls.intersection(&other.nulls).copied().collect();
        let mut pairs = BTreeSet::new();
        for p in &slots {
            let both = slots.iter().filter(|c| p != *c && self.survives(*p, **c) && other.survives(*p, **c));
            pairs.extend(both.map(|c| (*p, *c)));
        }
        *self = Above { nulls, pairs };
    }

    fn slots(&self) -> BTreeSet<usize> {
        self.pairs.iter().flat_map(|(p, c)| [*p, *c]).chain(self.nulls.iter().copied()).collect()
    }
}
