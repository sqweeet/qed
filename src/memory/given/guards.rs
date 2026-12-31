//! Fields that do not hold an object as long as some variable is not null.
//!
//! A walk with a second variable for the node before this one starts with null
//! there. Only then the first field of the list leads to the current node.

use std::collections::{BTreeMap, BTreeSet};

use super::frame::State;
use super::value::{Key, Place, Ptr, Tag};

/// By the variable: the object, and a field that does not hold it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Guards(BTreeMap<usize, BTreeSet<(Key, Place)>>);

impl Guards {
    /// What holds on both ways to a point of the program.
    pub fn join(a: &State, b: &State) -> Guards {
        let mut out = BTreeMap::new();
        for (slot, val) in &a.slots {
            let Some(other) = b.slots.get(slot) else { continue };
            let known = [a, b].iter().any(|state| state.guards.0.contains_key(slot));
            if !known && val.ptrs().all(Ptr::is_null) == other.ptrs().all(Ptr::is_null) {
                continue;
            }
            let found: BTreeSet<(Key, Place)> = a.held().chain(b.held())
                .filter(|(key, place)| place.key != 0 && [a, b].iter().all(|state| state.excludes(*slot, *key, place)))
                .collect();
            if !found.is_empty() {
                out.insert(*slot, found);
            }
        }
        Guards(out)
    }

    /// The variable gets another value.
    pub fn assign(&mut self, slot: usize) {
        self.0.remove(&slot);
    }

    /// These fields get a new value.
    pub fn fill(&mut self, places: &BTreeSet<Place>) {
        self.keep(&|(_, place)| !places.contains(place));
    }

    pub fn rename(&mut self, map: &dyn Fn(Key) -> Key) {
        self.replace(&|(key, place)| (map(key), Place { key: map(place.key), ..place }));
        self.keep(&|(key, place)| *key != 0 && place.key != 0);
    }

    /// Two fields may become one: nothing is known about that.
    pub fn retag(&mut self, map: &dyn Fn(Tag) -> Tag) {
        self.keep(&|(_, place)| map(place.tag) == place.tag);
    }

    fn keep(&mut self, stays: &dyn Fn(&(Key, Place)) -> bool) {
        self.0.values_mut().for_each(|found| found.retain(stays));
        self.0.retain(|_, found| !found.is_empty());
    }

    fn replace(&mut self, map: &dyn Fn((Key, Place)) -> (Key, Place)) {
        for found in self.0.values_mut() {
            *found = std::mem::take(found).into_iter().map(map).collect();
        }
    }
}

impl State {
    /// The objects with a name, and the fields that may hold them.
    fn held(&self) -> impl Iterator<Item = (Key, Place)> + '_ {
        let named = self.ptrs().filter(|ptr| ptr.key != 0);
        named.flat_map(|ptr| ptr.places.iter().map(|place| (ptr.key, *place)))
    }

    /// If the variable is not null, the field does not hold the object.
    fn excludes(&self, slot: usize, key: Key, place: &Place) -> bool {
        self.slots.get(&slot).is_some_and(|val| val.ptrs().all(Ptr::is_null))
            || self.guards.0.get(&slot).is_some_and(|found| found.contains(&(key, *place)))
            // Without an object of this name, what has the name on the other way is null here.
            || !self.held().any(|found| found == (key, *place))
    }

    /// The variable is not null here. If it always is, nothing gets here.
    pub fn not_null(&mut self, slot: usize) {
        self.live &= !self.slots.get(&slot).is_some_and(|val| val.ptrs().all(Ptr::is_null));
        let Some(found) = self.guards.0.remove(&slot) else { return };
        for ptr in self.ptrs_mut() {
            let key = ptr.key;
            ptr.places.retain(|place| !found.contains(&(key, *place)));
        }
    }
}
