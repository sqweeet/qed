//! The abstract state at one program point.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;

use super::above::{Above, Given};
use super::ownerless::Ownerless;
use super::spot::{Fresh, Spot};
use super::types::TyId;
use super::value::{Dead, Held, Loan, Owns, Pieces, Root, Val};
use crate::syntax::ast::Type;

#[derive(Debug, Clone, PartialEq)]
pub(super) struct State {
    /// False after `return`, `break` and `continue`.
    pub live: bool,
    /// The path calls a function that is not known to return yet. It adds
    /// nothing to other paths, but its code is still needed.
    pub vague: bool,
    slots: Vec<Rc<Val>>,
    /// Objects behind borrowed parameters. Only `held` is used.
    params: Vec<Rc<Val>>,
    /// Plain fields that got a new value on every path, so what the caller
    /// stored there does not matter any more.
    pub replaced: BTreeSet<Fresh>,
    /// Plain fields of loop elements that got a new value on every path of this
    /// iteration: `Val::id` of the element, its type, the field.
    pub reset: BTreeSet<(u32, TyId, usize)>,
    /// Releases of parameter memory so far: numbers of `Analyzer::doubts`.
    pub released: BTreeSet<u16>,
    /// `own` fields that hold null.
    pub empty: BTreeSet<Field>,
    /// `own` fields that lost some nodes of their chain to an owner that nobody
    /// follows. `Val::pieces` has the others.
    pub split: BTreeSet<Field>,
    /// Chains of a parameter that some path freed: (parameter, field), with
    /// the plain fields that got a new value on each of these paths.
    pub dropped: BTreeMap<(usize, usize), BTreeSet<usize>>,
    pub above: Above,
    /// Variables that are null on this path: freeing them at the end of their
    /// scope frees no node of the chain they were taken from.
    pub absent: BTreeSet<usize>,
    /// Plain fields that point to a local without an owner, see `follow.rs`.
    pub early: BTreeSet<(usize, Root, usize)>,
    /// The same for objects that a plain field of a parameter leads to. The key
    /// ends with true if there is only one: the field had it all the time.
    pub dropped_via: BTreeMap<(usize, Option<usize>, bool), BTreeSet<usize>>,
    /// Parameter, its plain field, and a plain field of the only object there,
    /// which surely has a new value.
    pub reset_via: BTreeSet<(usize, Option<usize>, usize)>,
    /// A plain field of a parameter leads to a node that lost the ones behind
    /// it. The plain fields of the parameter that are right after that.
    pub cut_via: BTreeMap<(usize, Option<usize>), BTreeSet<usize>>,
    /// Types of nodes that gave the ones behind them to an owner that nobody
    /// follows, reached through plain pointers. That part may live on.
    pub unlinked: BTreeSet<TyId>,
    /// Lost chains behind the plain fields of locals.
    pub ownerless: Ownerless,
    /// Paths `a.b.c` that are null.
    pub nulls: HashSet<Path>,
    /// Variables with the same pointer as a path: `let n = l.head`.
    pub names: HashSet<(usize, Path)>,
    /// Plain fields of a parameter that are right although the release of this
    /// number, a number of `Analyzer::doubts`, may have ended others.
    pub kept: BTreeSet<(usize, usize, u16)>,
}

/// An `own` field of the object that a root surely points to.
pub(super) type Field = (Root, usize);

/// A variable, and the fields that lead on from there.
pub(super) type Path = (usize, Vec<(Type, usize)>);

/// Which borrowers survive when contents of an object are released.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Except {
    /// Everything that is released lies below the object of this slot.
    pub slot: Option<usize>,
    pub id: u32,
}

impl Except {
    /// Does the slot, or an operand that was read from it, stay valid?
    pub fn spares(&self, slot: Option<usize>, val: &Val, above: &Above) -> bool {
        let is_above = |slot: usize| self.slot.is_some_and(|base| above.survives(slot, base));
        slot.is_some_and(is_above) || self.id != 0 && self.id == val.id
    }
}

impl State {
    pub fn new(slots: usize, params: usize) -> Self {
        let none = Rc::new(Val::none());
        Self {
            live: true,
            vague: false,
            slots: vec![none.clone(); slots],
            params: vec![none; params],
            replaced: BTreeSet::new(),
            reset: BTreeSet::new(),
            released: BTreeSet::new(),
            empty: BTreeSet::new(),
            split: BTreeSet::new(),
            dropped: BTreeMap::new(),
            above: Above::default(),
            absent: BTreeSet::new(),
            early: BTreeSet::new(),
            dropped_via: BTreeMap::new(),
            reset_via: BTreeSet::new(),
            cut_via: BTreeMap::new(),
            unlinked: BTreeSet::new(),
            ownerless: Ownerless::default(),
            nulls: HashSet::new(),
            names: HashSet::new(),
            kept: BTreeSet::new(),
        }
    }

    pub fn slot(&self, slot: usize) -> Rc<Val> {
        match self.slots.get(slot) {
            Some(val) => val.clone(),
            None => Rc::new(Val::none()),
        }
    }

    pub fn learn_nulls(&mut self, nulls: Vec<Path>) {
        self.nulls.extend(nulls);
    }

    /// Plain pointer variables lead nowhere if they are null, and those that own
    /// their object have no chain.
    pub fn learn_null_slots(&mut self, slots: &[usize]) {
        for &slot in slots {
            match self.slot(slot).is_owned() {
                true => self.slot_mut(slot).pieces.clear(),
                false => {
                    let above = self.above.assigned(slot, Given::Null);
                    self.set(slot, Val::none());
                    self.above = above;
                }
            }
        }
    }

    /// Every variable that owns something.
    pub fn owners(&self) -> impl Iterator<Item = &Val> {
        self.slots.iter().map(|val| &**val).filter(|val| val.is_owned())
    }

    /// Changes the pieces of all variables that have some.
    pub fn each_pieces(&mut self, change: impl Fn(&mut Pieces)) {
        for val in self.slots.iter_mut().filter(|val| !val.pieces.is_empty()) {
            change(&mut Rc::make_mut(val).pieces);
        }
    }

    pub fn set(&mut self, slot: usize, val: Val) {
        *self.slot_mut(slot) = val;
        self.above.forget(slot);
        self.absent.remove(&slot);
    }

    pub fn slot_mut(&mut self, slot: usize) -> &mut Val {
        if slot >= self.slots.len() {
            self.slots.resize(slot + 1, Rc::new(Val::none()));
        }
        Rc::make_mut(&mut self.slots[slot])
    }

    pub fn root(&self, root: Root) -> Rc<Val> {
        match root {
            Root::Slot(slot) => self.slot(slot),
            Root::Param(index) => self.params[index].clone(),
            Root::Holder => Rc::new(Val::none()),
        }
    }

    pub fn root_mut(&mut self, root: Root) -> &mut Val {
        match root {
            Root::Slot(slot) => self.slot_mut(slot),
            Root::Param(index) => Rc::make_mut(&mut self.params[index]),
            Root::Holder => unreachable!("only stored borrows refer to their holder"),
        }
    }

    /// Forgets slots created after `len`.
    pub fn truncate(&mut self, len: usize) {
        self.slots.truncate(len);
        self.above.truncate(len);
    }

    /// Every run of a loop body gives objects new ids. Those that are not in
    /// the state at its start mean nothing in the next run.
    pub fn forget_objects(&mut self, start: &State) {
        let slots = self.slots.iter_mut().enumerate().map(|(i, val)| (val, start.slots.get(i)));
        let params = self.params.iter_mut().zip(start.params.iter().map(Some));
        for (val, known) in slots.chain(params) {
            let stale = |h: &Held| h.has_ids() && known.is_none_or(|k| !k.held.contains(h));
            if val.held.iter().any(stale) {
                let val = Rc::make_mut(val);
                let carriers = val.carriers.take();
                for entry in std::mem::take(&mut val.held) {
                    val.hold(if stale(&entry) { entry.without_ids() } else { entry });
                }
                val.carriers = carriers;
            }
        }
    }

    /// Drops loans whose root is not one of the first `len` slots.
    pub fn forget_roots_from(&mut self, len: usize) {
        let stale = |l: &Loan| matches!(l.root, Root::Slot(s) if s >= len);
        for val in &mut self.slots {
            let held = val.held.iter().any(|h| h.loan.as_ref().is_some_and(stale));
            if held || val.loans.iter().any(stale) {
                let val = Rc::make_mut(val);
                val.loans.retain(|l| !stale(l));
                val.held.retain(|h| !h.loan.as_ref().is_some_and(stale));
            }
        }
    }

    /// The slots that some value points into.
    pub fn borrowed_slots(&self) -> HashSet<usize> {
        let vals = self.slots.iter().chain(&self.params);
        vals.flat_map(|val| val.loans.iter().chain(val.held.iter().filter_map(|h| h.loan.as_ref())))
            .filter_map(|loan| match loan.root {
                Root::Slot(slot) => Some(slot),
                Root::Param(_) | Root::Holder => None,
            })
            .collect()
    }

    /// `root` holds another object now. Pointers found through the old one
    /// are plain pointers from here on.
    pub fn unroot(&mut self, root: Root) {
        self.slots.iter_mut().for_each(|val| unroot(val, root));
    }

    pub fn roots(&self) -> impl Iterator<Item = (Root, &Rc<Val>)> {
        let slots = self.slots.iter().enumerate().map(|(i, val)| (Root::Slot(i), val));
        slots.chain(self.params.iter().enumerate().map(|(i, val)| (Root::Param(i), val)))
    }

    /// Plain fields of inner objects that hold a borrow which ends.
    pub fn ended_spots(&self, ending: &dyn Ending) -> Vec<Spot> {
        let mut out = Vec::new();
        for (root, val) in self.roots() {
            let ends = val.held.iter().filter(|h| h.at.is_some() && ending.entry(root, h) != Fate::Keep);
            out.extend(ends.filter_map(|h| h.at));
        }
        out
    }

    /// Applies the end of some memory to everything that points into it.
    pub fn end_loans(&mut self, ending: &dyn Ending, dead: &Rc<Dead>, except: Except) {
        for (slot, val) in self.slots.iter_mut().enumerate() {
            let spare = except.spares(Some(slot), val, &self.above);
            end_loans_of(val, Root::Slot(slot), ending, dead, spare);
        }
        for (index, val) in self.params.iter_mut().enumerate() {
            end_loans_of(val, Root::Param(index), ending, dead, true);
        }
    }

    /// Joins another path into this one. Slots that become owned on only some
    /// paths are added to `partly_owned`.
    pub fn join(&mut self, other: &State, partly_owned: &mut Vec<usize>) {
        if !other.live {
            return;
        }
        if !self.live || self.vague && !other.vague {
            *self = other.clone();
            return;
        }
        if other.vague && !self.vague {
            return;
        }
        let len = self.slots.len().max(other.slots.len());
        self.slots.resize(len, Rc::new(Val::none()));
        for (slot, mine) in self.slots.iter_mut().enumerate() {
            let theirs = match other.slots.get(slot) {
                Some(val) => val.clone(),
                None => Rc::new(Val::none()),
            };
            if Rc::ptr_eq(mine, &theirs) || *mine == theirs {
                continue;
            }
            let joined = mine.join(&theirs);
            if joined.owns == Owns::Maybe && !partly_owned.contains(&slot) {
                partly_owned.push(slot);
            }
            *mine = Rc::new(joined);
        }
        for (mine, theirs) in self.params.iter_mut().zip(&other.params) {
            if mine != theirs {
                *mine = Rc::new(mine.join(theirs));
            }
        }
        self.replaced.retain(|field| other.replaced.contains(field));
        self.reset.retain(|field| other.reset.contains(field));
        let before = self.released.clone();
        self.released.extend(&other.released);
        self.empty.retain(|field| other.empty.contains(field));
        self.split.extend(&other.split);
        self.above.join(&other.above);
        self.absent.retain(|slot| other.absent.contains(slot));
        self.early.extend(&other.early);
        other.dropped.iter().for_each(|(field, fresh)| add_drop(&mut self.dropped, *field, fresh));
        other.dropped_via.iter().for_each(|(at, fresh)| add_drop(&mut self.dropped_via, *at, fresh));
        self.reset_via.retain(|field| other.reset_via.contains(field));
        other.cut_via.iter().for_each(|(at, fresh)| add_drop(&mut self.cut_via, *at, fresh));
        self.unlinked.extend(&other.unlinked);
        self.ownerless.join(&other.ownerless);
        self.nulls.retain(|path| other.nulls.contains(path));
        self.names.retain(|name| other.names.contains(name));
        self.kept.retain(|field| other.kept.contains(field) || !other.released.contains(&field.2));
        self.kept.extend(other.kept.iter().filter(|field| !before.contains(&field.2)));
    }
}

pub(super) fn unroot(val: &mut Rc<Val>, root: Root) {
    if val.loans.iter().any(|l| l.root == root) {
        let val = Rc::make_mut(val);
        val.loans.retain(|l| l.root != root);
        val.raw = true;
    }
}

/// What the end of some memory means for one loan.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Fate {
    Keep,
    End,
    /// It ends in the object with this id. The root has others like it.
    EndIn(u32),
    /// It ends if two parameters lead to the same object.
    Doubt(u16),
}

/// Decides which borrows a release, a move or the end of a scope ends.
pub(super) trait Ending {
    fn loan(&self, loan: &Loan) -> Fate;

    /// The same for a borrow stored in the object at `place`.
    fn entry(&self, place: Root, held: &Held) -> Fate;
}

/// Fields that are fresh on one path only do not count.
pub(super) fn add_drop<K: Ord>(
    drops: &mut BTreeMap<K, BTreeSet<usize>>,
    field: K,
    fresh: &BTreeSet<usize>,
) {
    let known = drops.entry(field).or_insert_with(|| fresh.clone());
    known.retain(|at| fresh.contains(at));
}

/// Applies `ending` to the loans of `val` and to the borrows it holds.
pub(super) fn end_loans_of(
    val: &mut Rc<Val>,
    place: Root,
    ending: &dyn Ending,
    dead: &Rc<Dead>,
    spare: bool,
) {
    let own = !spare && val.loans.iter().any(|l| ending.loan(l) != Fate::Keep);
    let changes = |h: &Held| ending.entry(place, h) != Fate::Keep;
    let held = val.held.iter().any(changes);
    if !own && !held {
        return;
    }
    let val = Rc::make_mut(val);
    if own {
        for loan in std::mem::take(&mut val.loans) {
            match ending.loan(&loan) {
                Fate::Keep => val.add_loan(loan),
                Fate::End | Fate::EndIn(_) => {
                    val.dead.get_or_insert_with(|| dead.clone());
                }
                Fate::Doubt(doubt) => {
                    // An older doubt stays: either release may be the fatal one.
                    if loan.doubt != 0 {
                        val.add_loan(loan);
                    }
                    val.add_loan(Loan { doubt, ..loan });
                }
            }
        }
    }
    if held {
        let carriers = val.carriers.take();
        for entry in std::mem::take(&mut val.held) {
            match ending.entry(place, &entry) {
                Fate::Keep => val.hold(entry),
                Fate::End => val.hold(Held { loan: None, dead: Some(dead.clone()), ..entry }),
                Fate::EndIn(only) => {
                    val.hold(entry.clone());
                    val.hold(Held { loan: None, dead: Some(dead.clone()), only, ..entry });
                }
                Fate::Doubt(doubt) => {
                    if entry.loan.is_some_and(|l| l.doubt != 0) {
                        val.hold(entry.clone());
                    }
                    let loan = entry.loan.map(|l| Loan { doubt, ..l });
                    val.hold(Held { loan, ..entry });
                }
            }
        }
        val.carriers = carriers;
    }
}
