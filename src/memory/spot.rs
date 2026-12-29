//! Plain fields of objects that are parts of other objects. They tell two
//! fields of one type apart, and when a store surely replaces an old borrow.

use crate::syntax::ast::Type;

use super::types::{TyId, Types};
use super::value::{Held, BEYOND};

/// The plain field that holds a borrow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Spot {
    /// Type of the object, and the field.
    pub ty: TyId,
    pub offset: usize,
    /// `Val::id` of the object, or of the one it belongs to if that has only
    /// one object of this type. Zero if it may be any of them.
    pub object: u32,
}

/// A plain field that surely got a new value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Fresh {
    pub param: usize,
    /// The field is not in the object of the parameter itself, but in the only
    /// object of this type that its `own` field leads to.
    pub part: Option<(usize, TyId)>,
    pub offset: usize,
}

impl Types<'_> {
    /// Where the borrow is, seen from outside an object of type `ty` that had
    /// this entry. The object is not known by its id there.
    pub fn spot_in(&self, entry: &Held, ty: TyId) -> Option<Spot> {
        if let Some(spot) = entry.at {
            return Some(Spot { object: 0, ..spot });
        }
        let offset = entry.offset.filter(|at| *at != BEYOND)?;
        let object = self.name(ty);
        let is_plain = self.pointee(&object).is_some() && !self.owns_field(&object, offset);
        is_plain.then_some(Spot { ty, offset, object: 0 })
    }

    /// Does `field` of an object lead to exactly one object of type `part`?
    pub fn is_only_one(&self, object: &Type, field: usize, part: TyId) -> bool {
        let mut fields = self.pointee(object).into_iter().flat_map(|l| &l.owned_fields);
        let is_cells = self.is_cell_buffer(object, field);
        !is_cells && !self.is_link(part) && fields.any(|(at, ty)| *at == field && self.count(ty, part) == 1)
    }

    /// Objects of type `part` inside a value: none, one, or more.
    fn count(&self, value: &Type, part: TyId) -> usize {
        let id = self.id(value);
        if id == part {
            return 1;
        }
        if !self.has_part(id, part) {
            return 0;
        }
        match self.pointee(value) {
            Some(l) if !self.is_link(id) && l.live_elems.is_none() && l.map_drop.is_none() => {
                l.owned_fields.iter().map(|(_, ty)| self.count(ty, part)).sum()
            }
            _ => 2,
        }
    }
}
