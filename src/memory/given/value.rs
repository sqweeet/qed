//! What is known about one pointer, and about a value that holds pointers.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::diagnostics::Span;

use super::super::types::TyId;
use super::names::Renames;

/// Names one object, as long as some variable or field is known to lead to it.
/// Zero is no name.
pub(super) type Key = u32;

/// In a pair of fields: both belong to one object, whose name is not known.
pub(super) const ONE: Key = Key::MAX;

/// Objects that the analysis does not tell apart.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Tag {
    /// The newest object of one `new`, or all older ones.
    New { site: u32, old: bool },
    /// What a field of a foreign object led to at first.
    Field { site: u32, offset: usize, ty: TyId },
    /// Everything of this type further behind a foreign object.
    Deep { site: u32, ty: TyId },
}

impl Tag {
    pub fn site(self) -> u32 {
        let (Tag::New { site, .. } | Tag::Field { site, .. } | Tag::Deep { site, .. }) = self;
        site
    }

    pub fn at_site(self, site: u32) -> Tag {
        match self {
            Tag::New { old, .. } => Tag::New { site, old },
            Tag::Field { offset, ty, .. } => Tag::Field { site, offset, ty },
            Tag::Deep { ty, .. } => Tag::Deep { site, ty },
        }
    }

    /// A newer object gets the name of this one.
    pub fn older(self, newer: u32) -> Tag {
        match self {
            Tag::New { site, .. } if site == newer => Tag::New { site, old: true },
            Tag::Field { site, ty, .. } if site == newer => Tag::Deep { site, ty },
            _ => self,
        }
    }
}

/// The field `offset` of an object. Without a key it may be any object that
/// the tag stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Place {
    pub key: Key,
    pub tag: Tag,
    pub offset: usize,
}

/// Why an object must not be read through this pointer any more.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Dead {
    pub span: Span,
    /// Set if this happened in another function than the reader.
    pub func: usize,
    pub freed: bool,
    /// `free(a.b)` leaves null in the field.
    pub null: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub(super) struct Ptr {
    /// Where it may lead. Nothing: it is null, or no memory of interest.
    pub tags: BTreeSet<Tag>,
    pub key: Key,
    /// Objects that this one is not, and that it does not lead to.
    pub above: BTreeSet<Key>,
    /// Objects that this one is not.
    pub apart: BTreeSet<Key>,
    /// Every field that may hold this pointer now.
    pub places: BTreeSet<Place>,
    pub dead: Option<Rc<Dead>>,
}

impl Place {
    pub fn renamed(self, names: &Renames) -> impl Iterator<Item = Place> {
        (names.each)(self.key, self.offset).into_iter().map(move |key| Place { key, ..self })
    }
}

impl Ptr {
    pub fn is_null(&self) -> bool {
        self.tags.is_empty() && self.dead.is_none()
    }

    pub fn join(&self, other: &Ptr) -> Ptr {
        // What is known about the other object also holds for null.
        if self.is_null() {
            return other.clone();
        }
        if other.is_null() {
            return self.clone();
        }
        Ptr {
            tags: &self.tags | &other.tags,
            key: if self.key == other.key { self.key } else { 0 },
            above: &self.above & &other.above,
            apart: &self.apart & &other.apart,
            places: &self.places | &other.places,
            dead: self.dead.clone().or_else(|| other.dead.clone()),
        }
    }

    pub fn may_be(&self, other: &Ptr) -> bool {
        self.key != 0 && self.key == other.key || !self.tags.is_disjoint(&other.tags) && !self.is_apart(other)
    }

    pub fn is_apart(&self, other: &Ptr) -> bool {
        self.key != 0 && other.apart.contains(&self.key) || other.key != 0 && self.apart.contains(&other.key)
    }

    /// Another object has the name `key` from now on.
    pub fn forget(&mut self, key: Key) {
        if self.key == key {
            self.key = 0;
        }
        self.above.remove(&key);
        self.apart.remove(&key);
        self.places = forget_places(&self.places, key);
    }

    pub fn rename(&mut self, names: &Renames) {
        self.key = (names.one)(self.key);
        self.above = (names.all)(&self.above);
        self.apart = (names.all)(&self.apart);
        self.places = self.places.iter().flat_map(|place| place.renamed(names)).collect();
    }

    pub fn retag(&mut self, map: &dyn Fn(Tag) -> Tag) {
        self.tags = self.tags.iter().map(|tag| map(*tag)).collect();
        self.places = self.places.iter().map(|place| Place { tag: map(place.tag), ..*place }).collect();
    }
}

pub(super) fn forget_places(places: &BTreeSet<Place>, key: Key) -> BTreeSet<Place> {
    places.iter().map(|p| if p.key == key { Place { key: 0, ..*p } } else { *p }).collect()
}

/// The pointers in a value, by their offsets: one at zero, or those in the
/// fields of a struct or in the payload of an enum.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub(super) struct Val(pub Vec<(usize, Ptr)>);

impl Val {
    pub fn of(ptr: Ptr) -> Self {
        Self(vec![(0, ptr)])
    }

    pub fn ptr(&self) -> Ptr {
        self.0.first().map(|(_, ptr)| ptr.clone()).unwrap_or_default()
    }

    pub fn join(&self, other: &Val) -> Val {
        let mut out = self.clone();
        for (at, ptr) in &other.0 {
            out.add(*at, ptr);
        }
        out
    }

    pub fn add(&mut self, at: usize, ptr: &Ptr) {
        match self.0.binary_search_by_key(&at, |(offset, _)| *offset) {
            Ok(index) => self.0[index].1 = self.0[index].1.join(ptr),
            Err(index) => self.0.insert(index, (at, ptr.clone())),
        }
    }

    /// The bytes from `start` to `end` as a value of their own.
    pub fn part(&self, start: usize, end: usize) -> Val {
        let inside = self.0.iter().filter(|(at, _)| (start..end).contains(at));
        Val(inside.map(|(at, ptr)| (at - start, ptr.clone())).collect())
    }

    pub fn set_part(&mut self, start: usize, end: usize, part: Val) {
        self.0.retain(|(at, _)| !(start..end).contains(at));
        self.0.extend(part.0.into_iter().map(|(at, ptr)| (start + at, ptr)));
        self.0.sort_by_key(|(at, _)| *at);
    }

    pub fn ptrs(&self) -> impl Iterator<Item = &Ptr> {
        self.0.iter().map(|(_, ptr)| ptr)
    }

    pub fn ptrs_mut(&mut self) -> impl Iterator<Item = &mut Ptr> {
        self.0.iter_mut().map(|(_, ptr)| ptr)
    }
}
