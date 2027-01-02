//! Which types can hold a borrow at all, and which pointers lead to it.

use std::rc::Rc;

use crate::sema::ir::{CheckedProgram, TExprKind};
use crate::syntax::ast::Type;

use super::globals::each_expr_in;
use super::types::{add_types, struct_key, TyId, Types, ANY, UNKNOWN};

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

    /// The types of all pointers in the objects that a value of type `from`
    /// leads to, over any number of steps. `ANY` is among them if a `ptr` is
    /// on the way, whose object may hold everything.
    pub fn pointers_behind(&self, from: TyId) -> Rc<Vec<TyId>> {
        if from == ANY || from == UNKNOWN {
            return Rc::new(vec![ANY]);
        }
        if let Some(known) = self.behind.borrow().get(&from) {
            return known.clone();
        }
        let mut out = Vec::new();
        self.collect_behind(&self.name(from), &mut Vec::new(), &mut out);
        let out = Rc::new(out);
        self.behind.borrow_mut().insert(from, out.clone());
        out
    }

    fn collect_behind(&self, ty: &Type, seen: &mut Vec<TyId>, out: &mut Vec<TyId>) {
        let id = self.id(ty);
        if !self.tracks(ty) || seen.contains(&id) {
            return;
        }
        seen.push(id);
        let object = match ty {
            Type::Str => return,
            Type::Slice(inner) | Type::Pointer(inner) => &**inner,
            _ => ty,
        };
        let mut part = |field: &Type| {
            if self.tracks(field) {
                add_types(out, &[self.id(field)]);
                self.collect_behind(field, seen, out);
            }
        };
        match (struct_key(object).and_then(|key| self.layouts.get(&key)), object) {
            (Some(layout), _) => layout.fields.iter().for_each(|(_, field, _)| part(field)),
            (None, Type::Enum(..)) => self.payloads(object).for_each(part),
            (None, Type::Struct(..) | Type::Ptr) => add_types(out, &[ANY]),
            (None, _) if !std::ptr::eq(object, ty) => part(object),
            (None, _) => add_types(out, &[ANY]),
        }
        // The elements of a slice and what `*T` leads to may be read as a whole.
        if !std::ptr::eq(object, ty) && self.tracks(object) {
            add_types(out, &[self.id(object)]);
        }
    }

    /// Notes the casts of the program: without one, nothing but the owner of a
    /// `ptr` field can tell what is behind it.
    pub fn note_casts(&self, program: &CheckedProgram) {
        for func in program.functions.iter().chain(&program.tests) {
            each_expr_in(&func.body, &mut |e| match &e.kind {
                TExprKind::Cast { from_ty, to_ty, .. } if from_ty != to_ty && *to_ty != Type::Ptr && self.tracks(to_ty) => {
                    add_types(&mut self.casts.borrow_mut(), &[self.id(to_ty)]);
                }
                _ => {}
            });
        }
    }

    /// Can an object that `from` leads to have a pointer to a `goal`?
    pub fn may_lead_to(&self, from: TyId, goal: impl Fn(TyId) -> bool) -> bool {
        let behind = self.pointers_behind(from);
        let casts = self.casts.borrow();
        let hidden = casts.iter().filter(|_| behind.contains(&ANY));
        let is_goal = |ty: &TyId| *ty != ANY && goal(*ty);
        behind.iter().any(is_goal) || hidden.into_iter().any(|ty| is_goal(ty) || self.pointers_behind(*ty).iter().any(is_goal))
    }
}
