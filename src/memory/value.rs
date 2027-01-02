//! What the analysis knows about one pointer-like value: who frees it, which
//! owners it points into, and whether using it is still allowed.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::diagnostics::Span;

use super::part::Within;
use super::spot::Spot;
use super::types::{add_types, TyId};

/// Something that owns memory: a local slot, or the object behind a borrowed
/// parameter (which belongs to the caller and outlives the call).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Root {
    Slot(usize),
    Param(usize),
    /// The object that holds this borrow. Only used inside `Val::held`: such an
    /// entry stays true when the object moves to another owner.
    Holder,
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
    /// Read from a plain field of the root's object, or found through one if
    /// the field is not known. The language does not know who owns it, so the
    /// root's death does not end it.
    Via,
    /// Read from an object that such a plain pointer leads to. It dies when
    /// that object is changed through the same field.
    Beyond,
}

impl Reach {
    /// True for memory that the root owns.
    pub fn is_tied(self) -> bool {
        !matches!(self, Reach::Via | Reach::Beyond)
    }
}

/// One owner a borrowed value may point into. `ty` is the type of the
/// allocation, so replacing a string never invalidates a borrowed node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Loan {
    pub root: Root,
    pub reach: Reach,
    pub ty: TyId,
    /// Offset of the field of the root's object that leads here, if it is
    /// known. Releasing what another field owns does not end the loan.
    pub field: Option<usize>,
    /// Nonzero if this memory may be released already, provided that two
    /// parameters lead to the same object: a number of `Analyzer::doubts`.
    /// Only the caller can tell, see `Clash`.
    pub doubt: u16,
}

impl Loan {
    pub fn new(root: Root, reach: Reach, ty: TyId, field: Option<usize>) -> Self {
        Self { root, reach, ty, field, doubt: 0 }
    }

    /// What `field` of the object at `self` owns.
    pub fn part(&self, field: Option<usize>, ty: TyId) -> Loan {
        match self.reach {
            Reach::Whole => Loan::new(self.root, Reach::Inside, ty, field),
            Reach::Inside | Reach::Cells => Loan::new(self.root, Reach::Inside, ty, self.field),
            Reach::Via | Reach::Beyond => Loan::new(self.root, Reach::Beyond, ty, self.field),
        }
    }

    /// A loan of the object at `self`, whose own loans are relative to it.
    pub fn outside(&self, inner: &Loan) -> Loan {
        match self.reach {
            Reach::Whole => Loan { root: self.root, ..*inner },
            _ if inner.reach == Reach::Cells && self.reach.is_tied() => {
                Loan { root: self.root, field: self.field, ..*inner }
            }
            _ => self.part(None, inner.ty),
        }
    }
}

/// Can two known or unknown fields be the same one?
pub(super) fn may_match(a: Option<usize>, b: Option<usize>) -> bool {
    a.is_none() || b.is_none() || a == b
}

/// The offset of a borrow that is not in the holder itself, but in some object
/// that a plain pointer of the holder leads to.
pub(super) const BEYOND: usize = usize::MAX;

/// A borrow kept in a plain field of an object or of one of its parts.
/// `offset` is the field of the holder that is, or leads to, that place.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Held {
    pub offset: Option<usize>,
    /// Type of the field, so unrelated loads are not affected.
    pub ty: TyId,
    pub loan: Option<Loan>,
    pub dead: Option<Rc<Dead>>,
    /// The field that holds the borrow, if its object is only a part of the
    /// holder.
    pub at: Option<Spot>,
    /// Set if the borrow stays inside one part of the holder.
    pub within: Option<Within>,
    /// `Val::id` of the only object whose borrow is dead, if the holder has
    /// many of the same type. Zero if it may be any of them.
    pub only: u32,
    /// The object itself, which nobody owned, came from the place of the
    /// borrow. Whoever finds it in its new field reads from that place.
    pub itself: bool,
}

impl Held {
    pub fn new(offset: Option<usize>, ty: TyId, loan: Loan) -> Self {
        Self { offset, ty, loan: Some(loan), dead: None, at: None, within: None, only: 0, itself: false }
    }

    /// The same outside this function or loop, where ids mean nothing.
    pub fn without_ids(self) -> Self {
        Self { only: 0, at: self.at.map(|spot| Spot { object: 0, ..spot }), ..self }
    }

    pub fn has_ids(&self) -> bool {
        self.only != 0 || self.at.is_some_and(|spot| spot.object != 0)
    }

    /// True for a borrow of the holder itself.
    pub fn is_own(&self) -> bool {
        self.loan.is_some_and(|l| l.root == Root::Holder)
    }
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

/// Nodes that left a chain, see `pieces.rs`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Piece {
    /// Plain fields of the chain's owner that got a new value since.
    pub fresh: BTreeSet<usize>,
    /// Others stayed behind, and plain pointers may lead to both.
    pub split: bool,
    /// The chain has got nodes from elsewhere since.
    pub mixed: bool,
    /// They came right behind the first node, and nothing else was there. So if
    /// they are the new chain, only that node is lost. See `front.rs`.
    pub near: bool,
}

pub(super) type Pieces = BTreeMap<Loan, Piece>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Val {
    pub owns: Owns,
    /// An enum whose active payload may be a string. Such strings are always
    /// owned by the enum, even when its pointer payloads are borrowed.
    pub text: bool,
    /// An enum read from a place that owns its strings.
    pub lent: bool,
    /// A pointer of unknown ownership: `extern` results, casts from `ptr`,
    /// plain fields. The programmer may free it or hand it to an owner.
    pub raw: bool,
    /// A string literal or a constant array. Must never be freed.
    pub literal: bool,
    /// An element read from an owned raw buffer (`own data: *T`). Containers
    /// move such elements around by hand.
    pub cell: bool,
    /// A buffer of structs that own memory: freeing it leaves them alone.
    pub buffer: bool,
    /// Such a buffer on some paths, and another pointer on others.
    pub mixed: bool,
    pub loans: Vec<Loan>,
    /// Borrows stored inside an owned value.
    pub held: Vec<Held>,
    /// The payloads of an enum value, by type, that `loans` and `held` came
    /// with. Other payloads have none of them. `None` if that is not known.
    pub carriers: Option<Vec<TyId>>,
    /// Every pointer in the plain fields of the object is null or in `held`,
    /// see `known.rs`. A parameter's object is judged by the caller.
    pub known: bool,
    pub gone: Option<Gone>,
    pub dead: Option<Rc<Dead>>,
    /// Equal nonzero ids mean the same pointer.
    pub id: u32,
    /// This is all that an `own` field held before a `move a.b`.
    pub taken: Option<(Root, usize)>,
    /// The chains that nodes in this owned value came from.
    pub pieces: Pieces,
}

impl Val {
    /// Integers, null, and everything else that points to nothing.
    pub fn none() -> Self {
        Self {
            owns: Owns::No,
            text: false,
            lent: false,
            raw: false,
            literal: false,
            cell: false,
            buffer: false,
            mixed: false,
            loans: Vec::new(),
            held: Vec::new(),
            carriers: None,
            known: true,
            gone: None,
            dead: None,
            id: 0,
            taken: None,
            pieces: Pieces::new(),
        }
    }

    /// A number or something else that nothing done to other values can end.
    pub fn is_unattached(&self) -> bool {
        matches!(self.owns, Owns::No)
            && !(self.lent || self.raw || self.cell || self.buffer || self.mixed)
            && self.loans.is_empty()
            && self.held.is_empty()
            && self.carriers.is_none()
            && self.gone.is_none()
            && self.dead.is_none()
            && self.taken.is_none()
    }

    pub fn owned() -> Self {
        Self { owns: Owns::Yes, known: false, ..Self::none() }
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

    /// The only loan of the value. The same loan with and without a doubt, from
    /// two paths, counts as one.
    pub fn single_loan(&self) -> Option<Loan> {
        let (first, rest) = self.loans.split_first()?;
        let bare = |l: &Loan| Loan { doubt: 0, ..*l };
        rest.iter().all(|l| bare(l) == bare(first)).then(|| bare(first))
    }

    /// Loans that end with their owner, unlike pointers of unknown ownership.
    pub fn tied(&self) -> impl Iterator<Item = &Loan> {
        self.loans.iter().filter(|l| l.reach.is_tied())
    }

    /// Loans that a holder of this value has to remember. A caller knows more
    /// about the plain pointers of its arguments.
    pub fn lasting(&self) -> impl Iterator<Item = &Loan> {
        self.loans.iter().filter(|l| l.reach.is_tied() || matches!(l.root, Root::Param(_)))
    }

    pub fn add_loan(&mut self, loan: Loan) {
        if let Err(at) = self.loans.binary_search(&loan) {
            self.loans.insert(at, loan);
        }
    }

    /// A later store may go through any payload, so `carriers` is not known
    /// after it. Code that only copies entries sets it again.
    pub fn hold(&mut self, entry: Held) {
        self.carriers = None;
        let same = |h: &Held| {
            h.offset == entry.offset
                && h.ty == entry.ty
                && h.loan == entry.loan
                && (h.at, h.within, h.only, h.itself) == (entry.at, entry.within, entry.only, entry.itself)
                && h.dead.is_some() == entry.dead.is_some()
        };
        if !self.held.iter().any(same) {
            self.held.push(entry);
        }
    }

    /// An object moved into a plain field of this value struct. Its borrows
    /// are behind that field, and nobody follows what it borrowed from itself.
    pub fn hold_behind(&mut self, part: &Val) {
        for entry in part.held.iter().filter(|h| !h.is_own()) {
            self.hold(Held { offset: Some(BEYOND), ..entry.clone() });
        }
    }

    /// True if the borrows of this enum value are not those of the payload.
    pub fn is_other_payload(&self, payload: TyId) -> bool {
        self.carriers.as_ref().is_some_and(|carriers| !carriers.contains(&payload))
    }

    fn join_carriers(&self, other: &Val) -> Option<Vec<TyId>> {
        let borrows = |v: &Val| !v.loans.is_empty() || !v.held.is_empty() || v.dead.is_some();
        match (borrows(self), borrows(other)) {
            (_, false) => self.carriers.clone(),
            (false, true) => other.carriers.clone(),
            (true, true) => {
                let mut out = self.carriers.clone()?;
                add_types(&mut out, other.carriers.as_ref()?);
                Some(out)
            }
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
            raw: self.raw || other.raw,
            literal: self.literal || other.literal,
            cell: self.cell || other.cell,
            buffer: self.buffer || other.buffer,
            mixed: self.mixed
                || other.mixed
                || self.buffer != other.buffer && !(if self.buffer { other } else { self }).is_nothing(),
            loans: self.loans.clone(),
            held: self.held.clone(),
            carriers: None,
            known: self.known && other.known,
            gone: match (self.gone, other.gone) {
                (Some(a), Some(b)) => Some(Gone { always: a.always && b.always, ..a }),
                (Some(g), None) | (None, Some(g)) => Some(Gone { always: false, ..g }),
                (None, None) => None,
            },
            dead: self.dead.clone().or_else(|| other.dead.clone()),
            id: if self.id == other.id { self.id } else { 0 },
            taken: self.taken.filter(|_| self.taken == other.taken),
            pieces: self.pieces.clone(),
        };
        add_pieces(&mut out.pieces, &other.pieces);
        for loan in &other.loans {
            out.add_loan(*loan);
        }
        for entry in &other.held {
            out.hold(entry.clone());
        }
        out.carriers = self.join_carriers(other);
        out
    }
}

/// Fields that are fresh on one path only do not count.
pub(super) fn add_pieces(into: &mut Pieces, more: &Pieces) {
    for (from, piece) in more {
        let known = into.entry(*from).or_insert_with(|| piece.clone());
        known.fresh.retain(|at| piece.fresh.contains(at));
        known.split |= piece.split;
        known.mixed |= piece.mixed;
        known.near &= piece.near;
    }
}
