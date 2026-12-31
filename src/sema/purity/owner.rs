//! Places that free what they hold: giving them an outer value is an effect.
use std::collections::HashSet;

use crate::syntax::ast::Type;

use super::eval::{Cell, Checked, Eval};
use super::value::{can_be_given, container, Val};

impl Eval<'_> {
    pub(super) fn owns_field(&self, base: &Type, offset: usize) -> bool {
        container(base)
            .and_then(|key| self.layouts().get(&key))
            .is_some_and(|l| l.owned_fields.iter().any(|(at, _)| *at == offset))
    }

    /// An owner gets a value and will free it.
    pub(super) fn give(&self, ty: &Type, value: &Val, line: usize) -> Checked<()> {
        // The memory check sees what functions put into their own objects
        // (`E0406`), but nothing that a contract builds itself.
        let wraps = self.path.is_empty() && self.owns_outer(ty, &mut HashSet::new());
        if (value.outer || wraps) && can_be_given(ty, self.layouts()) {
            return self.refuse(format!("gives away a '{ty}' that it did not create"), line);
        }
        Ok(())
    }

    /// May fresh memory of this type lead to outer memory through places that
    /// free what they hold?
    pub(super) fn owns_outer(&self, ty: &Type, seen: &mut HashSet<Type>) -> bool {
        if !seen.insert(ty.clone()) {
            return false;
        }
        let layouts = self.layouts();
        let parts: Vec<(Cell, &Type)> = match ty {
            Type::Slice(elem) if ty.owned_elements(layouts).is_some() => vec![(Cell::Element((**elem).clone()), elem)],
            _ => {
                let Some(key) = container(ty) else { return false };
                let Some(layout) = layouts.get(&key) else { return false };
                let payloads = layout.enum_variants.iter().filter_map(|(_, ty)| Some((8, ty.as_ref()?)));
                let owned = layout.owned_fields.iter().map(|(offset, ty)| (*offset, ty));
                payloads.chain(owned).map(|(offset, ty)| (Cell::Field(key.clone(), offset), ty)).collect()
            }
        };
        parts.into_iter().any(|(cell, ty)| {
            let outer = self.mixed || self.held.get(&cell).is_some_and(|value| value.outer);
            can_be_given(ty, layouts) && (outer || self.owns_outer(ty, seen))
        })
    }

    pub(super) fn give_element(&self, elem: &Type, value: &Val, line: usize) -> Checked<()> {
        match Type::Slice(Box::new(elem.clone())).owned_elements(self.layouts()) {
            Some(_) => self.give(elem, value, line),
            None => Ok(()),
        }
    }
}
