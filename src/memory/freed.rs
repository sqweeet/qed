//! What dies together with a value, by type: the strings, slices and objects
//! that it owns, and those that a copy of a struct shares with the original.

use std::rc::Rc;

use crate::sema::ir::StructLayout;
use crate::syntax::ast::Type;

use super::types::{TyId, Types};

impl Types<'_> {
    /// True if the field is a buffer whose elements own memory. They have an
    /// owner of their own, so they do not die with the buffer.
    pub fn is_buffer(&self, base_ty: &Type, offset: usize) -> bool {
        self.pointee(base_ty).is_some_and(|l| l.buffers.contains(&offset) && self.is_buffer_of(l, offset))
    }

    fn is_buffer_of(&self, layout: &StructLayout, offset: usize) -> bool {
        let field = layout.owned_fields.iter().find(|(at, _)| *at == offset);
        field.is_some_and(|(_, ty)| matches!(ty, Type::Pointer(elem) if self.is_owner(elem)))
    }

    /// What dies when the field gets another value.
    pub fn released_from(&self, base_ty: &Type, offset: usize, ty: &Type) -> Rc<Vec<TyId>> {
        if self.is_buffer(base_ty, offset) { Rc::new(vec![self.id(ty)]) } else { self.released_with(ty) }
    }

    /// Types of everything that dies with an owned value of type `ty`,
    /// the value itself included.
    pub fn released_with(&self, ty: &Type) -> Rc<Vec<TyId>> {
        let id = self.id(ty);
        if let Some(known) = self.released.borrow().get(&id) {
            return known.clone();
        }
        let mut out = Vec::new();
        self.collect_released(ty, &mut out);
        out.sort_unstable();
        let out = Rc::new(out);
        self.released.borrow_mut().insert(id, out.clone());
        out
    }

    fn collect_released(&self, ty: &Type, out: &mut Vec<TyId>) {
        let id = self.id(ty);
        if out.contains(&id) {
            return;
        }
        out.push(id);
        for payload in self.payloads(ty) {
            if self.has_drop(payload) {
                self.collect_released(payload, out);
            }
        }
        if let Some(elem) = ty.owned_elements(self.layouts) {
            self.collect_released(elem, out);
        }
        let Some(layout) = self.pointee(ty) else { return };
        let cells = layout.live_elems.iter().map(|(_, _, elem)| elem);
        let map = layout.map_drop.iter().flat_map(|m| [&m.4, &m.5]);
        for elem in cells.chain(map).filter(|t| self.has_drop(t)) {
            self.collect_released(elem, out);
        }
        for (offset, field) in &layout.owned_fields {
            if self.is_buffer(ty, *offset) {
                add_unsorted(out, self.id(field));
            } else {
                self.collect_released(field, out);
            }
        }
    }

    /// What a copy of a value struct shares with the original, by type: these
    /// parts must not be released while the copy is in use.
    pub fn shared_parts(&self, ty: TyId) -> Rc<Vec<TyId>> {
        if let Some(known) = self.shared.borrow().get(&ty) {
            return known.clone();
        }
        let mut out = Vec::new();
        self.collect_shared(&self.name(ty), &mut out);
        out.sort_unstable();
        let out = Rc::new(out);
        self.shared.borrow_mut().insert(ty, out.clone());
        out
    }

    fn collect_shared(&self, ty: &Type, out: &mut Vec<TyId>) {
        let id = self.id(ty);
        if out.contains(&id) || !self.has_drop(ty) {
            return;
        }
        out.push(id);
        self.payloads(ty).for_each(|payload| self.collect_shared(payload, out));
        if self.is_owner(ty) {
            let fields = self.pointee(ty).into_iter().flat_map(|l| &l.owned_fields);
            fields.for_each(|(_, field)| self.collect_shared(field, out));
        }
    }
}

fn add_unsorted(set: &mut Vec<TyId>, ty: TyId) {
    if !set.contains(&ty) {
        set.push(ty);
    }
}
