//! Objects that a plain field of a local leads to. After `new Box { list: l }`
//! nobody owns the list, and what its plain fields borrow from itself is not
//! part of any `Val`. Only what a lost chain means for them is noted here.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::types::TyId;
use super::value::Dead;

/// A plain field: of the local's own object, or of the one that the given
/// plain field of it leads to. Then the type of that object and the field.
pub(super) type Place = (usize, Option<usize>, TyId, usize);

#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct Ownerless {
    /// Places that may point to freed nodes.
    lost: BTreeMap<Place, Rc<Dead>>,
    /// Places that surely got a value that does not lead into the chain there.
    fresh: BTreeSet<Place>,
    /// Places that may point to something behind this plain field of a local.
    leads: BTreeSet<(Place, (usize, usize))>,
}

impl Ownerless {
    pub fn lost(&self, place: &Place) -> Option<&Rc<Dead>> {
        self.lost.get(place)
    }

    /// The place gets a new value, which may come from behind these fields.
    pub fn store(&mut self, place: Place, sources: BTreeSet<(usize, usize)>) {
        let (slot, via, ty, offset) = place;
        self.forget_fresh(|at, field| (at, field) == (ty, offset));
        self.lost.remove(&place);
        self.leads.retain(|(at, _)| *at != place);
        if via.is_none() {
            // Another object is behind this field now.
            let is_old = |at: &Place| (at.0, at.1) == (slot, Some(offset));
            self.lost.retain(|at, _| !is_old(at));
            self.fresh.retain(|at| !is_old(at));
            self.leads.retain(|(at, from)| !is_old(at) && *from != (slot, offset));
        }
        if sources.is_empty() {
            self.fresh.insert(place);
        }
        self.leads.extend(sources.into_iter().map(|from| (place, from)));
    }

    /// A callee gave the place a new value, nobody knows which one.
    pub fn refresh(&mut self, place: &Place) {
        self.lost.remove(place);
    }

    /// The chain behind the plain field `from` of a local lost nodes. `inside`
    /// are the fields of its holder that can point to them, all but `kept`.
    pub fn lose(&mut self, from: (usize, usize), inside: impl Iterator<Item = Place>, kept: Option<Place>, dead: &Rc<Dead>) {
        let outside = self.leads.iter().filter(|(_, at)| *at == from).map(|(place, _)| *place);
        let lost: Vec<_> = inside.filter(|place| !self.fresh.contains(place)).chain(outside).collect();
        for place in lost.into_iter().filter(|place| Some(*place) != kept) {
            self.lost.entry(place).or_insert_with(|| dead.clone());
        }
    }

    pub fn forget_fresh(&mut self, is_changed: impl Fn(TyId, usize) -> bool) {
        self.fresh.retain(|(.., ty, offset)| !is_changed(*ty, *offset));
    }

    /// The local is another object from here on.
    pub fn forget(&mut self, slot: usize) {
        self.lost.retain(|at, _| at.0 != slot);
        self.fresh.retain(|at| at.0 != slot);
        self.leads.retain(|(at, from)| at.0 != slot && from.0 != slot);
    }

    pub fn join(&mut self, other: &Self) {
        for (place, dead) in &other.lost {
            self.lost.entry(*place).or_insert_with(|| dead.clone());
        }
        self.fresh.retain(|place| other.fresh.contains(place));
        self.leads.extend(&other.leads);
    }
}
