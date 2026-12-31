//! The part of the heap that a call can see. A function that gives nothing away
//! changes and reads only what its arguments lead to, so the rest stays with the
//! caller. That makes such calls cheap, and equal ones common.

use std::collections::BTreeSet;

use super::heap::{join_cell, Heap};
use super::value::{Tag, Val};

impl Heap {
    /// Takes out what these values lead to.
    pub fn take_part(&mut self, vals: &[Val]) -> Heap {
        let tags: BTreeSet<Tag> = vals.iter().flat_map(Val::ptrs).flat_map(|ptr| &ptr.tags).copied().collect();
        let seen = self.reach(&tags, 0);
        let mut part = Heap::default();
        let (cells, rest) = std::mem::take(&mut self.cells).into_iter().partition(|((tag, _), _)| seen.contains(tag));
        (part.cells, self.cells) = (cells, rest);
        let (pairs, rest) = std::mem::take(&mut self.pairs).into_iter().partition(|(tag, _)| seen.contains(tag));
        (part.pairs, self.pairs) = (pairs, rest);
        // The fields that hold these objects may belong to others.
        let places = vals.iter().flat_map(Val::ptrs).flat_map(|ptr| &ptr.places);
        let places = places.chain(part.pairs.values().flatten().flat_map(|(a, b)| [a, b]));
        let sites: BTreeSet<u32> = seen.iter().map(|tag| tag.site()).chain(places.map(|place| place.tag.site())).collect();
        part.rings = &self.rings & &seen;
        part.groups = &self.groups & &sites;
        part.foreign = &self.foreign & &sites;
        part
    }

    /// Puts it back.
    pub fn add_part(&mut self, part: Heap) {
        for (place, cell) in part.cells {
            join_cell(&mut self.cells, place, &cell);
        }
        for (tag, pairs) in part.pairs {
            self.pairs.entry(tag).or_default().extend(pairs);
        }
        self.rings.extend(part.rings);
        self.groups.extend(part.groups);
        self.foreign.extend(part.foreign);
    }
}
