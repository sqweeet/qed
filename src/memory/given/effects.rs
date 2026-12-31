//! What a call did, as far as the variables of the caller must know it. What
//! it did to the objects themselves is in the heap that it returns.

use std::collections::BTreeSet;

use super::frame::{Given, State};
use super::heap::Heap;
use super::value::{Key, Place, Ptr, Tag, Val};

/// `base.offset = ptr`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Stored {
    pub base: BTreeSet<Tag>,
    pub base_key: Key,
    pub offset: usize,
    pub tags: BTreeSet<Tag>,
    pub key: Key,
    pub above: BTreeSet<Key>,
    pub apart: BTreeSet<Key>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Effects {
    pub gives: BTreeSet<Given>,
    pub stores: BTreeSet<Stored>,
    /// Where it created objects.
    pub made: BTreeSet<u32>,
}

/// The end of a function: its result and what it left behind.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Out {
    pub result: Val,
    pub heap: Heap,
    pub effects: Effects,
    pub gone: BTreeSet<Key>,
    pub left: BTreeSet<(Key, usize)>,
}

impl Effects {
    pub fn join(&mut self, other: &Effects) {
        self.gives.extend(other.gives.iter().cloned());
        self.stores.extend(other.stores.iter().cloned());
        self.made.extend(&other.made);
    }

    /// Without what could only happen to objects behind these pointers.
    pub fn without(&self, nulls: &BTreeSet<Key>) -> Effects {
        let mut out = self.clone();
        out.gives.retain(|given| !nulls.contains(&given.key) && given.above.is_disjoint(nulls));
        out.stores.retain(|stored| !nulls.contains(&stored.key) && !nulls.contains(&stored.base_key));
        out
    }

    /// The function creates a newer object in the same place.
    pub fn age(&mut self, site: u32) {
        let made = |tag: &Tag| tag.site() == site;
        let old = |set: &BTreeSet<Tag>| set.iter().any(made);
        if self.gives.iter().any(|g| old(&g.tags) || old(&g.content)) || self.stores.iter().any(|s| old(&s.tags) || old(&s.base)) {
            let made = std::mem::take(&mut self.made);
            *self = Effects { made, ..self.renamed(&|key| key, &BTreeSet::clone, &|tag| tag.older(site)) };
        }
    }

    /// The same in the words of another function. `all`: for sets of objects
    /// that something does not lead to.
    pub fn renamed(
        &self,
        one: &dyn Fn(Key) -> Key,
        all: &dyn Fn(&BTreeSet<Key>) -> BTreeSet<Key>,
        tag: &dyn Fn(Tag) -> Tag,
    ) -> Effects {
        let tags = |set: &BTreeSet<Tag>| set.iter().map(|t| tag(*t)).collect();
        let gives = self.gives.iter().map(|given| Given {
            key: one(given.key),
            tags: tags(&given.tags),
            content: tags(&given.content),
            above: all(&given.above),
            apart: all(&given.apart),
            dead: given.dead.clone(),
        });
        let stores = self.stores.iter().map(|stored| Stored {
            base: tags(&stored.base),
            base_key: one(stored.base_key),
            offset: stored.offset,
            tags: tags(&stored.tags),
            key: one(stored.key),
            above: all(&stored.above),
            apart: all(&stored.apart),
        });
        Effects { gives: gives.collect(), stores: stores.collect(), made: self.made.clone() }
    }
}

impl Out {
    pub fn join(&mut self, other: &Out) {
        self.result = self.result.join(&other.result);
        self.heap.join(&other.heap);
        self.effects.join(&other.effects);
        self.gone = &self.gone & &other.gone;
        self.left = &self.left & &other.left;
    }
}

impl State {
    /// Applies them to the variables. The heap is already that after the call.
    pub fn apply(&mut self, effects: &Effects) {
        for stored in &effects.stores {
            let base = Ptr { tags: stored.base.clone(), key: stored.base_key, ..Ptr::default() };
            let ptr = Ptr {
                tags: stored.tags.clone(),
                key: stored.key,
                above: stored.above.clone(),
                apart: stored.apart.clone(),
                ..Ptr::default()
            };
            self.link(&base, &ptr);
            let place = |tag: &Tag| Place { key: base.key, tag: *tag, offset: stored.offset };
            self.held_in(&ptr, &base.tags.iter().map(place).collect());
        }
        effects.gives.iter().for_each(|given| self.end_pointers(given));
    }
}
