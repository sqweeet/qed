//! What the analysis knows about one pointer-like value: who frees it, which
//! owners it points into, and whether using it is still allowed.

use std::rc::Rc;

use crate::diagnostics::Span;

use super::types::{add_types, TyId};

/// Something that owns memory: a local slot, or the object behind a borrowed
/// parameter (which belongs to the caller and outlives the call).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Root {
    Slot(usize),
    Param(usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Reach {
    /// The allocation the root itself points to.
    Whole,
    /// Memory owned by the root's object: an `own` field, a slice field, an
    /// element of a standard container. It dies when the root replaces or
    /// releases contents of this type.
    Inside,
    /// The element buffer of a standard container (`Vec.data`, `Map.vals`).
    Cells,
    /// Found through a plain pointer stored in the root's object. The language
    /// does not know who owns it, so the root's death does not end it.
    Via,
}

/// One owner a borrowed value may point into. `ty` is the type of the
/// allocation, so replacing a string never invalidates a borrowed node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Loan {
    pub root: Root,
    pub reach: Reach,
    pub ty: TyId,
    /// Offset of the `own` field of the root's object that leads here, if it is
    /// known. Releasing what another field owns does not end the loan.
    pub field: Option<usize>,
}

/// A borrow kept in a plain field of an object. `offset` is known only for
/// stores made directly on the object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Held {
    pub offset: Option<usize>,
    /// Type of the field, so unrelated loads are not affected.
    pub ty: TyId,
    pub loan: Option<Loan>,
    pub dead: Option<Rc<Dead>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Owns {
    No,
    Yes,
    /// Owned on some paths. Only slots with a hidden owner may be in this state.
    Maybe,
}

/// Why a borrowed value can no longer be used.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Dead {
    pub owner: String,
    pub cause: Cause,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Cause {
    Freed,
    Moved,
    Replaced,
    /// Another string was stored in this place of a `str[]`.
    Overwritten,
    /// The owner is alive, but a call or a field store may have released
    /// the part this value points to.
    Changed,
    /// A part of the owner, perhaps this one, was moved to a new owner.
    Taken,
    LeftScope,
    ArenaEnded,
}

/// The slot's own value was given away or freed. `always` is false when only
/// some paths did it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Gone {
    pub freed: bool,
    pub span: Span,
    pub always: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Val {
    pub owns: Owns,
    /// An enum whose active payload may be a string. Such strings are always
    /// owned by the enum, even when its pointer payloads are borrowed.
    pub text: bool,
    /// An enum read from a place that owns its strings.
    pub lent: bool,
    /// Types of plain fields inside the object that lead back into the object.
    pub loops: Vec<TyId>,
    /// A pointer of unknown ownership: `extern` results, casts from `ptr`,
    /// plain fields. The programmer may free it or hand it to an owner.
    pub raw: bool,
    /// A string literal. Must never be freed.
    pub literal: bool,
    /// An element read from an owned raw buffer (`own data: *T`). Containers
    /// move such elements around by hand.
    pub cell: bool,
    pub loans: Vec<Loan>,
    /// Borrows stored inside an owned value.
    pub held: Vec<Held>,
    pub gone: Option<Gone>,
    pub dead: Option<Rc<Dead>>,
    /// Equal nonzero ids mean the same pointer.
    pub id: u32,
}

impl Val {
    /// Integers, null, and everything else that points to nothing.
    pub fn none() -> Self {
        Self {
            owns: Owns::No,
            text: false,
            lent: false,
            loops: Vec::new(),
            raw: false,
            literal: false,
            cell: false,
            loans: Vec::new(),
            held: Vec::new(),
            gone: None,
            dead: None,
            id: 0,
        }
    }

    pub fn owned() -> Self {
        Self { owns: Owns::Yes, ..Self::none() }
    }

    pub fn raw() -> Self {
        Self { raw: true, ..Self::none() }
    }

    pub fn literal() -> Self {
        Self { literal: true, ..Self::none() }
    }

    pub fn borrowed(loans: Vec<Loan>) -> Self {
        Self { loans, ..Self::none() }
    }

    /// Null, an empty variant, or the result of a recursive call that is not
    /// known yet. Parts of such a value are nothing as well.
    pub fn is_nothing(&self) -> bool {
        !self.is_owned() && !self.may_be_foreign()
    }

    /// True if the holder of this value has something to free.
    pub fn is_owned(&self) -> bool {
        self.owns != Owns::No || self.text
    }

    /// True if the value may be a pointer that this slot must not free.
    pub fn may_be_foreign(&self) -> bool {
        self.raw || self.literal || self.lent || !self.loans.is_empty() || self.dead.is_some()
    }

    /// Loans that end with their owner, unlike pointers of unknown ownership.
    pub fn tied(&self) -> impl Iterator<Item = &Loan> {
        self.loans.iter().filter(|l| l.reach != Reach::Via)
    }

    pub fn add_loan(&mut self, loan: Loan) {
        if let Err(at) = self.loans.binary_search(&loan) {
            self.loans.insert(at, loan);
        }
    }

    pub fn hold(&mut self, entry: Held) {
        let same = |h: &Held| {
            h.offset == entry.offset
                && h.ty == entry.ty
                && h.loan == entry.loan
                && h.dead.is_some() == entry.dead.is_some()
        };
        if !self.held.iter().any(same) {
            self.held.push(entry);
        }
    }

    pub fn join(&self, other: &Val) -> Val {
        let foreign = self.may_be_foreign() || other.may_be_foreign();
        let owns = match (self.owns, other.owns) {
            (Owns::No, Owns::No) if self.text && other.lent || self.lent && other.text => Owns::Maybe,
            (Owns::No, Owns::No) => Owns::No,
            (Owns::Maybe, _) | (_, Owns::Maybe) => Owns::Maybe,
            _ if foreign => Owns::Maybe,
            _ => Owns::Yes,
        };
        let mut out = Val {
            owns,
            text: self.text || other.text,
            lent: self.lent || other.lent,
            loops: self.loops.clone(),
            raw: self.raw || other.raw,
            literal: self.literal || other.literal,
            cell: self.cell || other.cell,
            loans: self.loans.clone(),
            held: self.held.clone(),
            gone: match (self.gone, other.gone) {
                (Some(a), Some(b)) => Some(Gone { always: a.always && b.always, ..a }),
                (Some(g), None) | (None, Some(g)) => Some(Gone { always: false, ..g }),
                (None, None) => None,
            },
            dead: self.dead.clone().or_else(|| other.dead.clone()),
            id: if self.id == other.id { self.id } else { 0 },
        };
        add_types(&mut out.loops, &other.loops);
        for loan in &other.loans {
            out.add_loan(*loan);
        }
        for entry in &other.held {
            out.hold(entry.clone());
        }
        out
    }
}
