//! The state of one function, and what happens to it when an object is loaded,
//! stored or given away.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::facts::Facts;
use super::guards::Guards;
use super::heap::{Cell, Heap};
use super::super::types::TyId;
use super::names::Renames;
use super::spot::Index;
use super::steps::Steps;
use super::value::{Dead, Key, Place, Ptr, Tag, Val};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct State {
    pub live: bool,
    pub slots: BTreeMap<usize, Val>,
    /// Operands that wait for the others.
    pub pending: Vec<Val>,
    pub heap: Heap,
    /// Objects of the caller that are freed on every path.
    pub gone: BTreeSet<Key>,
    /// Fields of such objects that got a new value on every path.
    pub left: BTreeSet<(Key, usize)>,
    pub steps: Steps,
    pub facts: Facts,
    pub guards: Guards,
}

/// An object that was given away, and what its new owner frees with it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Given {
    pub key: Key,
    pub tags: BTreeSet<Tag>,
    pub content: BTreeSet<Tag>,
    pub above: BTreeSet<Key>,
    pub apart: BTreeSet<Key>,
    pub dead: Rc<Dead>,
    /// Only what surely leads to the object counts.
    pub sure: bool,
}

impl Given {
    /// Does this pointer lead to the object or to something that it owns?
    fn hits(&self, ptr: &Ptr) -> bool {
        if ptr.key != 0 && ptr.key == self.key {
            return true;
        }
        if self.sure || ptr.key != 0 && self.above.contains(&ptr.key) {
            return false;
        }
        let is_apart = ptr.key != 0 && self.apart.contains(&ptr.key) || self.key != 0 && ptr.apart.contains(&self.key);
        !ptr.tags.is_disjoint(&self.content) || !is_apart && !ptr.tags.is_disjoint(&self.tags)
    }
}

impl State {
    pub fn join(&mut self, other: State) {
        if !other.live {
            return;
        }
        if !self.live {
            *self = other;
            return;
        }
        self.guards = Guards::join(self, &other);
        for (slot, val) in &other.slots {
            let joined = self.slots.get(slot).map_or_else(|| val.clone(), |mine| mine.join(val));
            self.slots.insert(*slot, joined);
        }
        for (mine, theirs) in self.pending.iter_mut().zip(&other.pending) {
            *mine = mine.join(theirs);
        }
        self.steps.join(&other.steps, &self.heap, &other.heap);
        self.facts.join(&other.facts);
        self.heap.join(&other.heap);
        self.gone = &self.gone & &other.gone;
        self.left = &self.left & &other.left;
    }

    pub fn ptrs(&self) -> impl Iterator<Item = &Ptr> {
        self.slots.values().chain(&self.pending).flat_map(Val::ptrs)
    }

    pub fn ptrs_mut(&mut self) -> impl Iterator<Item = &mut Ptr> {
        self.slots.values_mut().chain(&mut self.pending).flat_map(Val::ptrs_mut)
    }

    pub fn forget(&mut self, key: Key) {
        self.rename(&|k| if k == key { 0 } else { k });
    }

    pub fn rename(&mut self, map: &dyn Fn(Key) -> Key) {
        let all = |keys: &BTreeSet<Key>| keys.iter().map(|key| map(*key)).filter(|key| *key != 0).collect();
        let names = Renames { one: map, each: &|key, _| vec![map(key)], all: &all };
        self.ptrs_mut().for_each(|ptr| ptr.rename(&names));
        self.heap.rename(&names);
        self.steps.rename(map);
        self.facts.rename(map);
        self.guards.rename(map);
    }

    pub fn retag(&mut self, map: &dyn Fn(Tag) -> Tag) {
        self.ptrs_mut().for_each(|ptr| ptr.retag(map));
        self.heap.retag(map);
        self.guards.retag(map);
    }

    /// No object has this name here. So nothing leads to it, whatever other ways
    /// to the next point of the program say about it.
    pub fn nobody(&mut self, key: Key) {
        for ptr in self.ptrs_mut().filter(|ptr| !ptr.is_null()) {
            ptr.above.insert(key);
            ptr.apart.insert(key);
        }
        for cell in self.heap.cells.values_mut().filter(|cell| !cell.tags.is_empty() && !cell.first) {
            cell.above.insert(key);
        }
    }

    /// These fields hold nothing of what they held before.
    pub fn leave(&mut self, gone: &dyn Fn(&Place) -> bool) {
        self.ptrs_mut().for_each(|ptr| ptr.places.retain(|place| !gone(place)));
        self.heap.leave(gone);
    }

    /// Nobody reads the fields of this object again.
    pub fn end_object(&mut self, key: Key) {
        if key == 0 {
            return;
        }
        self.leave(&|place| place.key == key);
        for cell in self.heap.cells.values_mut() {
            cell.stale.remove(&key);
        }
    }

    /// This field of the object holds nothing that was given away.
    pub fn freshen(&mut self, base: &Ptr, offset: usize) {
        for tag in &base.tags {
            if let Some(cell) = self.heap.cells.get_mut(&(*tag, offset)) {
                cell.stale.remove(&base.key);
            }
        }
    }

    /// `ptr` was just read from a field. Who does not lead to any object that
    /// holds it, and is not the same object, does not lead to it either.
    pub fn note_holders(&mut self, ptr: &Ptr) {
        let holders: BTreeSet<Key> = ptr.places.iter().map(|place| place.key).collect();
        if ptr.key == 0 || holders.is_empty() || holders.contains(&0) {
            return;
        }
        let is_other = |p: &Ptr| ptr.is_apart(p) || p.places.iter().all(|place| place.key != 0 && !holders.contains(&place.key));
        for other in self.ptrs_mut().filter(|p| p.above.is_superset(&holders) && is_other(p)) {
            other.above.insert(ptr.key);
            other.apart.insert(ptr.key);
        }
    }

    /// `base` got its only pointer, so it leads to nothing but what is behind
    /// that.
    pub fn note_whole(&mut self, base: &Ptr, ptr: &Ptr) {
        let mut above = self.apart_from(base);
        if !ptr.is_null() {
            above.retain(|key| ptr.above.contains(key));
        }
        for other in self.ptrs_mut().filter(|p| base.key != 0 && p.key == base.key) {
            other.above.extend(&above);
        }
    }

    /// `base` leads to `ptr` from now on, and so does all that leads to `base`.
    pub fn link(&mut self, base: &Ptr, ptr: &Ptr) {
        let mut known: BTreeMap<Key, BTreeSet<Tag>> = BTreeMap::new();
        let mut used: BTreeSet<Key> = BTreeSet::new();
        for p in self.ptrs() {
            used.extend(&p.above);
            if p.key != 0 {
                known.entry(p.key).or_default().extend(&p.tags);
            }
        }
        self.heap.cells.values().for_each(|cell| used.extend(&cell.above));
        used.retain(|key| !ptr.above.contains(key));
        if used.is_empty() {
            return;
        }
        let reached = self.heap.reach(&ptr.tags, 0);
        used.retain(|key| ptr.key == *key || known.get(key).is_none_or(|tags| !tags.is_disjoint(&reached)));
        let State { slots, pending, heap, .. } = self;
        let changes = |above: &BTreeSet<Key>, tags: &BTreeSet<Tag>, heap: &Heap| {
            !above.is_disjoint(&used)
                && (base.key == 0 || !above.contains(&base.key))
                && !heap.reach(tags, base.key).is_disjoint(&base.tags)
        };
        for p in slots.values_mut().chain(pending).flat_map(Val::ptrs_mut) {
            if changes(&p.above, &p.tags, heap) {
                p.above.retain(|key| !used.contains(key));
            }
        }
        let cells = heap.cells.iter().filter(|(_, cell)| changes(&cell.above, &cell.tags, heap));
        let places: Vec<_> = cells.map(|(place, _)| *place).collect();
        for place in places {
            let cell = heap.cells.get_mut(&place).expect("just found");
            cell.above.retain(|key| !used.contains(key));
        }
    }

    /// The object of `ptr` is not there any more for all who held it.
    pub fn end_pointers(&mut self, given: &Given) {
        for ptr in self.ptrs_mut().filter(|ptr| ptr.dead.is_none()) {
            if given.hits(ptr) {
                ptr.dead = Some(given.dead.clone());
            }
        }
        let good: BTreeSet<Key> = self.ptrs().filter(|ptr| ptr.dead.is_none()).map(|ptr| ptr.key).collect();
        self.facts.end(&|key| good.contains(&key) || key != given.key && given.above.contains(&key));
    }

    /// The same for fields. `own` are the fields through which the object owns
    /// its content.
    pub fn end_fields(&mut self, given: &Given, places: &BTreeSet<Place>, own: &BTreeSet<(Tag, usize)>) {
        for place in places.iter().filter(|place| !given.sure || place.key != 0) {
            let new = || Cell { first: true, ..Cell::default() };
            let cell = self.heap.cells.entry((place.tag, place.offset)).or_insert_with(new);
            cell.stale.entry(place.key).or_insert_with(|| given.dead.clone());
        }
        if given.sure {
            return;
        }
        for (place, cell) in &mut self.heap.cells {
            if !own.contains(place) && !cell.tags.is_disjoint(&given.content) {
                cell.stale.entry(0).or_insert_with(|| given.dead.clone());
            }
        }
    }

    /// The names of objects that are not this one.
    fn apart_from(&self, ptr: &Ptr) -> BTreeSet<Key> {
        let mut out = &ptr.above | &ptr.apart;
        if ptr.key != 0 {
            out.extend(self.ptrs().filter(|p| p.key != 0 && p.key != ptr.key && p.apart.contains(&ptr.key)).map(|p| p.key));
        }
        out
    }

    /// The pointer in a field, or in the element with this number.
    pub fn load(&self, base: &Ptr, offset: usize, ty: TyId, index: Index) -> Ptr {
        let mut out = Ptr::default();
        let (others, none) = (self.apart_from(base), BTreeSet::new());
        let mut above: Option<BTreeSet<Key>> = None;
        for tag in &base.tags {
            let targets = self.heap.targets(*tag, offset, ty);
            let cell = self.heap.cells.get(&(*tag, offset));
            for (key, dead) in cell.iter().flat_map(|cell| &cell.stale) {
                let other = *key != 0
                    && (others.contains(key)
                        || *key == base.key && index.is_some_and(|number| self.steps.is_good(*key, offset, number)));
                if !other {
                    out.dead.get_or_insert_with(|| dead.clone());
                }
            }
            if targets.is_empty() {
                continue;
            }
            let first = cell.is_none_or(|cell| cell.first) && self.heap.foreign.contains(&tag.site());
            if first {
                out.places.insert(Heap::unknown(tag.site()));
            }
            let known = cell.filter(|_| !first).map(|cell| cell.above.clone()).unwrap_or_default();
            above = Some(above.map_or(known.clone(), |above| &above & &known));
            out.places.insert(Place { key: base.key, tag: *tag, offset });
            out.tags.extend(targets);
        }
        if out.tags.is_empty() {
            return out;
        }
        let twins: Vec<_> = out.places.iter().map(|place| self.heap.twins(&out.tags, place, if place.key == base.key { &others } else { &none })).collect();
        out.places.extend(twins.into_iter().flatten());
        out.above = above.unwrap_or_default();
        out.above.extend(&base.above);
        if base.key != 0 && base.tags.is_disjoint(&self.heap.rings) {
            out.above.insert(base.key);
        }
        out.apart = out.above.clone();
        out.apart.extend(self.ptrs().filter(|p| p.key != 0 && p.places.is_empty()).map(|p| p.key));
        out
    }

    /// `base.offset = ptr`. `weak`: it is one element of many.
    pub fn store(&mut self, base: &Ptr, offset: usize, ptr: &Ptr, weak: bool) {
        let single = !weak && base.tags.len() == 1 && base.tags.iter().all(|tag| self.heap.is_single(*tag));
        let named = !weak && base.key != 0 && base.tags.iter().all(|tag| !self.heap.is_group(*tag));
        let others = self.apart_from(base);
        self.facts.change(base.key, offset, &others);
        if !weak && ptr.is_null() {
            self.facts.note_empty(base.key, offset);
        } else if !weak && ptr.dead.is_none() {
            self.facts.note_target(base.key, offset, ptr.key);
        }
        let mut ptr = ptr.clone();
        if named || single {
            let gone = |place: &Place| {
                place.offset == offset
                    && (named && place.key == base.key || single && base.tags.contains(&place.tag))
            };
            self.leave(&gone);
            ptr.places.retain(|place| !gone(place));
            self.left.insert((base.key, offset));
        }
        for tag in &base.tags {
            if single {
                self.heap.cells.insert((*tag, offset), Cell::default());
            } else if let Some(cell) = self.heap.cells.get_mut(&(*tag, offset)).filter(|_| named) {
                cell.stale.remove(&base.key);
            }
        }
        if ptr.is_null() {
            return;
        }
        let places: BTreeSet<Place> = base.tags.iter().map(|tag| Place { key: base.key, tag: *tag, offset }).collect();
        for target in &ptr.tags {
            let both = ptr.places.iter().flat_map(|old| places.iter().map(move |new| (*old, *new)));
            // One object does not have two tags.
            let both = both.filter(|(old, new)| old.key != new.key || new.key == 0 || old.tag == new.tag);
            let both: Vec<_> = both.filter(|(old, new)| old != new || new.key == 0 || weak).collect();
            if !both.is_empty() {
                self.heap.pairs.entry(*target).or_default().extend(both);
            }
        }
        if base.key == 0 || !ptr.above.contains(&base.key) {
            let reached = self.heap.reach(&ptr.tags, base.key);
            if !reached.is_disjoint(&base.tags) {
                self.heap.rings.extend(&reached);
            }
        }
        self.link(base, &ptr);
        for tag in &base.tags {
            self.heap.put(*tag, offset, &ptr);
        }
        self.held_in(&ptr, &places);
    }

    /// All that may be this pointer may be in these fields too.
    pub fn held_in(&mut self, ptr: &Ptr, places: &BTreeSet<Place>) {
        self.guards.fill(places);
        for other in self.ptrs_mut().filter(|other| other.may_be(ptr)) {
            other.places.extend(places);
        }
    }
}
