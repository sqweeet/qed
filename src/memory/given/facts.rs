//! What single fields of objects with a name surely hold.

use std::collections::{BTreeMap, BTreeSet};

use super::value::Key;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Facts {
    /// Fields that are null.
    empty: BTreeSet<(Key, usize)>,
    /// Fields that lead to the object with this name.
    leads: BTreeMap<(Key, usize), Key>,
}

impl Facts {
    pub fn is_empty(&self, object: Key, offset: usize) -> bool {
        self.empty.contains(&(object, offset))
    }

    pub fn target(&self, object: Key, offset: usize) -> Option<Key> {
        self.leads.get(&(object, offset)).copied()
    }

    pub fn note_empty(&mut self, object: Key, offset: usize) {
        if object != 0 {
            self.empty.insert((object, offset));
        }
    }

    pub fn note_target(&mut self, object: Key, offset: usize, target: Key) {
        if object != 0 && target != 0 {
            self.leads.insert((object, offset), target);
        }
    }

    /// The field of `object` changes, or that of any object. `others`: those that
    /// it is not.
    pub fn change(&mut self, object: Key, offset: usize, others: &BTreeSet<Key>) {
        let stays = |(key, at): &(Key, usize)| *at != offset || *key != object && others.contains(key);
        self.empty.retain(stays);
        self.leads.retain(|place, _| stays(place));
    }

    /// Some object is gone. `is_good`: it is not the one with this name.
    pub fn end(&mut self, is_good: &dyn Fn(Key) -> bool) {
        self.leads.retain(|_, to| is_good(*to));
    }

    /// A call may have changed these fields.
    pub fn change_all(&mut self, offsets: &BTreeSet<usize>) {
        self.empty.retain(|(_, at)| !offsets.contains(at));
        self.leads.retain(|(_, at), _| !offsets.contains(at));
    }

    pub fn rename(&mut self, map: &dyn Fn(Key) -> Key) {
        let empty = std::mem::take(&mut self.empty).into_iter().map(|(key, at)| (map(key), at));
        self.empty = empty.filter(|(key, _)| *key != 0).collect();
        let leads = std::mem::take(&mut self.leads).into_iter().map(|((key, at), to)| ((map(key), at), map(to)));
        self.leads = leads.filter(|((key, _), to)| *key != 0 && *to != 0).collect();
    }

    pub fn join(&mut self, other: &Facts) {
        self.empty = &self.empty & &other.empty;
        self.leads.retain(|place, to| other.leads.get(place) == Some(to));
    }
}
