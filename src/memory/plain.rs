//! Which types can hold a borrow at all.

use crate::syntax::ast::Type;

use super::types::{struct_key, TyId, Types};

impl Types<'_> {
    /// True if an owned value of this type has a pointer without an owner, in
    /// itself or in something that it owns. Everything not known counts.
    pub fn can_borrow(&self, ty: &Type) -> bool {
        let id = self.id(ty);
        if let Some(known) = self.borrowers.borrow().get(&id) {
            return *known;
        }
        let found = self.has_plain(ty, &mut Vec::new());
        self.borrowers.borrow_mut().insert(id, found);
        found
    }

    fn has_plain(&self, ty: &Type, seen: &mut Vec<TyId>) -> bool {
        let id = self.id(ty);
        if !self.tracks(ty) || *ty == Type::Str || seen.contains(&id) {
            return false;
        }
        seen.push(id);
        match ty {
            Type::Slice(elem) => match ty.owned_elements(self.layouts) {
                Some(_) => self.has_plain(elem, seen),
                None => self.tracks(elem),
            },
            // Only the strings of an enum surely belong to it.
            Type::Enum(..) => self.payloads(ty).any(|payload| match payload {
                Type::Enum(..) => self.has_plain(payload, seen),
                _ => *payload != Type::Str && self.tracks(payload),
            }),
            Type::Pointer(inner) => self.has_plain_field(inner, seen),
            Type::Struct(..) if self.is_owner(ty) => self.has_plain_field(ty, seen),
            _ => true,
        }
    }

    fn has_plain_field(&self, object: &Type, seen: &mut Vec<TyId>) -> bool {
        let Some(layout) = struct_key(object).and_then(|key| self.layouts.get(&key)) else {
            return true;
        };
        if let Some((_, _, elem)) = &layout.live_elems {
            // The buffer of a `Vec`.
            return self.has_plain(elem, seen);
        }
        layout.fields.iter().filter(|(_, field, _)| self.tracks(field)).any(|(_, field, at)| {
            let is_own = layout.owned_fields.iter().any(|(own, _)| own == at)
                || matches!(field, Type::Enum(..))
                || self.is_owner(field);
            !is_own || self.has_plain(field, seen)
        })
    }
}
