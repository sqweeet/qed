//! The abstract state at one program point.

use std::collections::HashSet;
use std::rc::Rc;

use super::value::{Dead, Loan, Owns, Root, Val};

#[derive(Debug, Clone, PartialEq)]
pub(super) struct State {
    /// False after `return`, `break` and `continue`.
    pub live: bool,
    slots: Vec<Rc<Val>>,
    /// Objects behind borrowed parameters. Only `held` is used.
    params: Vec<Rc<Val>>,
}

/// Which borrowers survive when contents of an object are released.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Except {
    pub slot: Option<usize>,
    pub id: u32,
}

impl State {
    pub fn new(slots: usize, params: usize) -> Self {
        let none = Rc::new(Val::none());
        Self { live: true, slots: vec![none.clone(); slots], params: vec![none; params] }
    }

    pub fn slot(&self, slot: usize) -> Rc<Val> {
        match self.slots.get(slot) {
            Some(val) => val.clone(),
            None => Rc::new(Val::none()),
        }
    }

    pub fn set(&mut self, slot: usize, val: Val) {
        *self.slot_mut(slot) = val;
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
        }
    }

    pub fn root_mut(&mut self, root: Root) -> &mut Val {
        match root {
            Root::Slot(slot) => self.slot_mut(slot),
            Root::Param(index) => Rc::make_mut(&mut self.params[index]),
        }
    }

    /// Forgets slots created after `len`.
    pub fn truncate(&mut self, len: usize) {
        self.slots.truncate(len);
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
                Root::Param(_) => None,
            })
            .collect()
    }

    /// `root` holds another object now. Pointers found through the old one
    /// are plain pointers from here on.
    pub fn unroot(&mut self, root: Root) {
        self.slots.iter_mut().for_each(|val| unroot(val, root));
    }

    pub fn end_loans(&mut self, ends: &dyn Fn(&Loan) -> bool, dead: &Rc<Dead>, except: Except) {
        for (slot, val) in self.slots.iter_mut().enumerate() {
            let spare = except.slot == Some(slot) || (except.id != 0 && except.id == val.id);
            end_loans_of(val, ends, dead, spare);
        }
        for val in &mut self.params {
            end_loans_of(val, ends, dead, true);
        }
    }

    /// Joins another path into this one. Slots that become owned on only some
    /// paths are added to `partly_owned`.
    pub fn join(&mut self, other: &State, partly_owned: &mut Vec<usize>) {
        if !other.live {
            return;
        }
        if !self.live {
            *self = other.clone();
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
    }
}

pub(super) fn unroot(val: &mut Rc<Val>, root: Root) {
    if val.loans.iter().any(|l| l.root == root) {
        let val = Rc::make_mut(val);
        val.loans.retain(|l| l.root != root);
        val.raw = true;
    }
}

/// Marks `val` dead if one of its loans ends.
pub(super) fn end_loans_of(
    val: &mut Rc<Val>,
    ends: &dyn Fn(&Loan) -> bool,
    dead: &Rc<Dead>,
    spare: bool,
) {
    let own = !spare && val.loans.iter().any(ends);
    let held = val.held.iter().any(|h| h.loan.as_ref().is_some_and(ends));
    if !own && !held {
        return;
    }
    let val = Rc::make_mut(val);
    if own {
        val.loans.retain(|l| !ends(l));
        val.dead.get_or_insert_with(|| dead.clone());
    }
    if held {
        for entry in &mut val.held {
            if entry.loan.as_ref().is_some_and(ends) {
                entry.loan = None;
                entry.dead = Some(dead.clone());
            }
        }
        // One dead entry per field is enough to report.
        let mut kept: Vec<super::value::Held> = Vec::new();
        for entry in val.held.drain(..) {
            let known = entry.dead.is_some()
                && kept.iter().any(|k| k.dead.is_some() && k.offset == entry.offset && k.ty == entry.ty);
            if !known {
                kept.push(entry);
            }
        }
        val.held = kept;
    }
}
