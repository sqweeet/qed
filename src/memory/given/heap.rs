//! Which fields lead to which objects, and which of them must not be read.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::super::types::TyId;
use super::names::Renames;
use super::value::{Dead, Key, Place, Ptr, Tag, ONE};

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub(super) struct Cell {
    pub tags: BTreeSet<Tag>,
    /// A foreign object may still hold here what it held at first.
    pub first: bool,
    /// `Ptr::above` of what is stored here.
    pub above: BTreeSet<Key>,
    /// The object was given away, and this field may still lead to it. The
    /// name of the object with the field, or zero for any one of the tag.
    pub stale: BTreeMap<Key, Rc<Dead>>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub(super) struct Heap {
    pub cells: BTreeMap<(Tag, usize), Cell>,
    /// Two fields that may hold the same pointer, by its target.
    pub pairs: BTreeMap<Tag, BTreeSet<(Place, Place)>>,
    /// Objects that may lead to themselves.
    pub rings: BTreeSet<Tag>,
    /// Arrays: a store changes one element of many.
    pub groups: BTreeSet<u32>,
    /// Objects that existed before, or that C made.
    pub foreign: BTreeSet<u32>,
}

impl Heap {
    /// Does the tag stand for one object?
    pub fn is_single(&self, tag: Tag) -> bool {
        match tag {
            Tag::New { old, .. } => !old && !self.is_group(tag),
            Tag::Field { .. } => !self.is_group(tag),
            Tag::Deep { .. } => false,
        }
    }

    /// What a field of a foreign object holds before anybody changes it.
    fn first(&self, tag: Tag, offset: usize, ty: TyId) -> Option<Tag> {
        match tag {
            Tag::New { site, .. } if !self.foreign.contains(&site) => None,
            Tag::New { site, old: false } => Some(Tag::Field { site, offset, ty }),
            Tag::New { site, .. } | Tag::Field { site, .. } | Tag::Deep { site, .. } => Some(Tag::Deep { site, ty }),
        }
    }

    /// Where the field may lead.
    pub fn targets(&self, tag: Tag, offset: usize, ty: TyId) -> BTreeSet<Tag> {
        match self.cells.get(&(tag, offset)) {
            None => self.first(tag, offset, ty).into_iter().collect(),
            Some(cell) => {
                let first = self.first(tag, offset, ty).filter(|_| cell.first);
                cell.tags.iter().copied().chain(first).collect()
            }
        }
    }

    /// The other fields that may hold what this one holds. `others`: objects
    /// that are not the one with this field.
    pub fn twins(&self, tags: &BTreeSet<Tag>, place: &Place, others: &BTreeSet<Key>) -> BTreeSet<Place> {
        // One object may have two names: a variable has one, and who reads it
        // from a field gives it another.
        let may_be = |other: &Place| (other.tag, other.offset) == (place.tag, place.offset) && !others.contains(&other.key);
        let mut out = BTreeSet::new();
        for (a, b) in tags.iter().filter_map(|tag| self.pairs.get(tag)).flatten() {
            for (here, there) in [(a, b), (b, a)] {
                if may_be(here) {
                    let key = if there.key == ONE { place.key } else { there.key };
                    out.insert(Place { key, ..*there });
                }
            }
        }
        out
    }

    /// May two elements of this array hold the same pointer?
    pub fn repeats(&self, array: Key, offset: usize) -> bool {
        let is_here = |place: &Place| {
            place.offset == offset && (place.key == array || [0, ONE].contains(&place.key) && self.is_group(place.tag))
        };
        self.pairs.values().flatten().any(|(a, b)| is_here(a) && is_here(b))
    }

    /// The field gets a new value, or its object is gone: it holds nothing of
    /// what it held before.
    pub fn leave(&mut self, gone: &dyn Fn(&Place) -> bool) {
        for pairs in self.pairs.values_mut() {
            pairs.retain(|(a, b)| !gone(a) && !gone(b));
        }
        self.pairs.retain(|_, pairs| !pairs.is_empty());
    }

    /// Everything that these objects lead to, and they themselves. `above`:
    /// leaves out what is known not to lead back to this object.
    pub fn reach(&self, tags: &BTreeSet<Tag>, above: Key) -> BTreeSet<Tag> {
        let mut out = tags.clone();
        let mut work: Vec<Tag> = tags.iter().copied().collect();
        while let Some(tag) = work.pop() {
            let mut next: Vec<Tag> = Vec::new();
            for (_, cell) in self.cells.range((tag, 0)..=(tag, usize::MAX)) {
                if above == 0 || !cell.above.contains(&above) || !self.is_single(tag) {
                    next.extend(&cell.tags);
                }
            }
            next.extend(self.pristine(tag));
            work.extend(next.into_iter().filter(|tag| out.insert(*tag)));
        }
        out
    }

    /// Foreign objects lead to those further behind, whose types are not known.
    /// Those are the ones that somebody has met.
    fn pristine(&self, tag: Tag) -> Vec<Tag> {
        let site = tag.site();
        if !self.foreign.contains(&site) {
            return Vec::new();
        }
        let met = self.cells.iter().flat_map(|((tag, _), cell)| cell.tags.iter().chain([tag]));
        let is_top = matches!(tag, Tag::New { .. });
        met.filter(|t| t.site() == site && (is_top && **t != tag || matches!(t, Tag::Deep { .. }))).copied().collect()
    }

    /// Something may hold the objects of this place that nobody can see.
    pub fn unknown(site: u32) -> Place {
        Place { key: 0, tag: Tag::New { site, old: true }, offset: usize::MAX }
    }

    pub fn is_group(&self, tag: Tag) -> bool {
        self.groups.contains(&tag.site())
    }

    pub fn rename(&mut self, names: &Renames) {
        for ((_, offset), cell) in &mut self.cells {
            cell.above = (names.all)(&cell.above);
            for (key, dead) in std::mem::take(&mut cell.stale) {
                for key in (names.each)(key, *offset) {
                    cell.stale.entry(key).or_insert_with(|| dead.clone());
                }
            }
        }
        for pairs in self.pairs.values_mut() {
            let both = |(a, b): &(Place, Place)| {
                if a.key == ONE {
                    return vec![(*a, *b)];
                }
                if a.key == b.key && a.tag == b.tag && (names.one)(a.key) == 0 {
                    let one = |place: &Place| Place { key: ONE, ..*place };
                    return vec![(one(a), one(b))];
                }
                let others: Vec<Place> = b.renamed(names).collect();
                a.renamed(names).flat_map(move |a| others.clone().into_iter().map(move |b| (a, b))).collect::<Vec<_>>()
            };
            *pairs = pairs.iter().flat_map(both).collect();
        }
    }

    /// All objects with fields that something is known about, and these fields.
    pub fn holders(&self) -> BTreeSet<(Key, usize)> {
        let stale = self.cells.iter().flat_map(|((_, offset), cell)| cell.stale.keys().map(|key| (*key, *offset)));
        let pairs = self.pairs.values().flatten().flat_map(|(a, b)| [a, b]);
        stale.chain(pairs.filter(|place| place.key != ONE).map(|place| (place.key, place.offset))).collect()
    }

    pub fn retag(&mut self, map: &dyn Fn(Tag) -> Tag) {
        let mut cells: BTreeMap<(Tag, usize), Cell> = BTreeMap::new();
        for ((tag, offset), mut cell) in std::mem::take(&mut self.cells) {
            cell.tags = cell.tags.iter().map(|tag| map(*tag)).collect();
            join_cell(&mut cells, (map(tag), offset), &cell);
        }
        self.cells = cells;
        self.rings = self.rings.iter().map(|tag| map(*tag)).collect();
        let moved = |p: &Place| Place { tag: map(p.tag), ..*p };
        for (tag, pairs) in std::mem::take(&mut self.pairs) {
            let pairs = pairs.iter().map(|(a, b)| (moved(a), moved(b)));
            self.pairs.entry(map(tag)).or_default().extend(pairs);
        }
    }

    /// The other way to this point of the program.
    pub fn join(&mut self, other: &Heap) {
        for (place, cell) in &mut self.cells {
            cell.first |= !other.cells.contains_key(place);
        }
        for (place, cell) in &other.cells {
            let first = cell.first || !self.cells.contains_key(place);
            join_cell(&mut self.cells, *place, &Cell { first, ..cell.clone() });
        }
        for (tag, pairs) in &other.pairs {
            self.pairs.entry(*tag).or_default().extend(pairs);
        }
        self.rings.extend(&other.rings);
        self.groups.extend(&other.groups);
        self.foreign.extend(&other.foreign);
    }

    /// The pointer is stored in this field, next to what is there.
    pub fn put(&mut self, tag: Tag, offset: usize, ptr: &Ptr) {
        let first = !self.cells.contains_key(&(tag, offset));
        let mut cell = Cell { tags: ptr.tags.clone(), first, above: ptr.above.clone(), stale: BTreeMap::new() };
        if let Some(dead) = &ptr.dead {
            cell.stale.insert(0, dead.clone());
        }
        join_cell(&mut self.cells, (tag, offset), &cell);
    }
}

pub(super) fn join_cell(cells: &mut BTreeMap<(Tag, usize), Cell>, place: (Tag, usize), cell: &Cell) {
    let Some(mine) = cells.get_mut(&place) else {
        cells.insert(place, cell.clone());
        return;
    };
    if !cell.tags.is_empty() {
        mine.above = if mine.tags.is_empty() { cell.above.clone() } else { &mine.above & &cell.above };
    }
    mine.tags.extend(&cell.tags);
    mine.first |= cell.first;
    for (key, dead) in &cell.stale {
        mine.stale.entry(*key).or_insert_with(|| dead.clone());
    }
}
