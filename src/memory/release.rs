//! What a function does to memory of its parameters. The caller applies it to
//! the arguments.

use std::collections::{BTreeMap, BTreeSet};

use super::types::TyId;
use super::value::{Loan, Reach, Root};

/// A release of memory that belongs to a parameter, or that plain pointers
/// stored in it lead to (`via`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Release {
    pub param: usize,
    pub via: bool,
    pub field: Option<usize>,
    /// The field lost its chain of nodes, so that no plain pointer to one of
    /// them can be right.
    pub chain: bool,
}

impl Release {
    /// Where the released memory of type `ty` was.
    pub fn place(&self, ty: TyId) -> Loan {
        let reach = if self.via { Reach::Beyond } else { Reach::Inside };
        Loan::new(Root::Param(self.param), reach, ty, self.field)
    }
}

/// The function uses `used` after the release `by`. Both belong to parameters,
/// so a call where they are the same memory is an error.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Clash {
    pub used: Loan,
    pub by: Release,
    /// Both concern nodes of one kind of linked structure. The pointers between
    /// its nodes are trusted, see `Types::trusted_nodes`.
    pub nodes: bool,
}

/// A clash inside an object that a parameter leads to. The function cannot tell
/// the parts of that object apart, but its caller may.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Later {
    /// Where the object is. There may be many: the clash is about each of them
    /// alone.
    pub object: Loan,
    /// Both sides refer to the object as parameter 0.
    pub clash: Clash,
    pub types: Vec<TyId>,
}

/// An object lost what one of its fields owned.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Loss {
    /// Type of the object, and the field if it is known.
    pub owner: TyId,
    pub field: Option<usize>,
    /// Type of the lost value.
    pub part: TyId,
    /// The value has a new owner. Otherwise it was freed.
    pub moved: bool,
    /// Pointers to the nodes of a chain are followed by `fields.rs` instead.
    pub chain: bool,
    /// The object is the one a root points to, not something inside it.
    pub outer: bool,
    /// The object had been taken out of the argument before. The others that
    /// are still there lost nothing, unless it went back.
    pub out: bool,
}

/// A part of parameter `from` belongs to the object at `into` now. `offset` is
/// the field that owns it, if known.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Move {
    pub from: usize,
    pub into: Loan,
    pub offset: Option<usize>,
}

/// Losses, each with the plain fields of its object that surely got a new value
/// after it.
pub(super) type Losses = BTreeMap<Loss, BTreeSet<usize>>;
