//! Borrows kept in the plain fields of objects.
//!
//! An object remembers them in `Val::held`. Borrows of the object itself have
//! the root `Holder`, so they stay true when the object gets another owner.

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::Type;

use super::super::types::{ANY, UNKNOWN};
use super::super::value::{may_match, Held, Loan, Reach, Root, Val, BEYOND};
use super::place::field_in;
use super::Analyzer;

impl Analyzer<'_> {
    /// The borrows of `value` in a field of type `ty`. Those of a value struct
    /// go to the fields of the struct that can hold them.
    pub(super) fn held(&self, offset: Option<usize>, ty: &Type, value: &Val) -> Vec<Held> {
        let entry = |offset, ty: &Type, loan| Held { offset, ty: self.ctx.types.id(ty), loan: Some(loan), dead: None };
        let Some(at) = offset else { return value.lasting().map(|loan| entry(None, ty, *loan)).collect() };
        let leaves = self.ctx.types.leaves(ty);
        let mut out = Vec::new();
        for loan in value.lasting() {
            let fits = |leaf: &Type| self.related(loan.ty, self.ctx.types.id(leaf));
            let unknown = !leaves.iter().any(|(_, leaf)| fits(leaf));
            for (rel, leaf) in leaves.iter().filter(|(_, leaf)| unknown || fits(leaf)) {
                out.push(entry(Some(at + rel), leaf, *loan));
            }
        }
        out
    }

    /// Records that `value` is stored without ownership in the object that
    /// `object` points to. Rejects borrows the object may outlive.
    pub(super) fn hold_in(
        &mut self,
        object: &Val,
        offset: Option<usize>,
        ty: &Type,
        value: &Val,
        span: Span,
    ) -> Result<(), CompileError> {
        self.check_alive(value, span)?;
        if let (Some(root), Some(at)) = (self.exact_root(object), offset) {
            // A direct store replaces what the field held before.
            for (rel, leaf) in self.ctx.types.leaves(ty) {
                let offset = Some(at + rel);
                self.replace_field(root, at + rel);
                if matches!(root, Root::Param(_)) && value.raw {
                    let ty = self.ctx.types.id(&leaf);
                    let loan = Some(Loan::new(Root::Holder, Reach::Via, ty, offset));
                    self.state.root_mut(root).hold(Held { offset, ty, loan, dead: None });
                }
            }
        }
        self.hold_value(object, offset, ty, value, span)
    }

    /// Adds the borrows of `value` to those the object holds already.
    pub(super) fn hold_value(
        &mut self,
        object: &Val,
        offset: Option<usize>,
        ty: &Type,
        value: &Val,
        span: Span,
    ) -> Result<(), CompileError> {
        for entry in self.held(offset, ty, value) {
            self.hold_entry(object, entry, span)?;
        }
        // The value may have been moved here without an owner. Its own borrows
        // are behind this field then. What it borrowed from itself is unknown
        // from now on.
        for entry in value.held.iter().filter(|h| !h.is_own()) {
            self.check_hold(object, entry, span)?;
            for target in &object.loans {
                let target = if target.reach.is_tied() { *target } else { Loan { reach: Reach::Beyond, ..*target } };
                self.hold_at(&target, Held { offset: Some(BEYOND), ..entry.clone() });
            }
        }
        Ok(())
    }

    /// The field at `offset` gets a new value: what the old one held is gone.
    pub(super) fn replace_field(&mut self, root: Root, offset: usize) {
        if self.state.root(root).held.iter().any(|h| h.offset == Some(offset)) {
            self.state.root_mut(root).held.retain(|h| h.offset != Some(offset));
        }
        if let Root::Param(index) = root {
            self.state.replaced.insert((index, offset));
            for ((param, _), fresh) in &mut self.state.dropped {
                if *param == index {
                    fresh.insert(offset);
                }
            }
        }
    }

    /// The object gets a part, and the borrows that the part holds.
    pub(super) fn hold_part(
        &mut self,
        object: &Val,
        field: Option<usize>,
        held: &[Held],
        span: Span,
    ) -> Result<(), CompileError> {
        for entry in held {
            let entry = Held { offset: field, ..entry.clone() };
            self.hold_seen(object, entry, &|target, own| target.part(field, own.ty).outside(own), span)?;
        }
        Ok(())
    }

    /// Records an entry whose own loans are translated for every object that
    /// `object` may point to.
    pub(super) fn hold_seen(
        &mut self,
        object: &Val,
        entry: Held,
        outside: &dyn Fn(&Loan, &Loan) -> Loan,
        span: Span,
    ) -> Result<(), CompileError> {
        let Some(own) = entry.loan.filter(|_| entry.is_own()) else {
            return self.hold_entry(object, entry, span);
        };
        for target in &object.loans {
            self.hold_at(target, Held { loan: Some(outside(target, &own)), ..entry.clone() });
        }
        Ok(())
    }

    pub(super) fn hold_entry(&mut self, object: &Val, entry: Held, span: Span) -> Result<(), CompileError> {
        self.check_hold(object, &entry, span)?;
        for target in &object.loans {
            self.hold_at(target, entry.clone());
        }
        Ok(())
    }

    /// The object must not outlive what it borrows.
    fn check_hold(&mut self, object: &Val, entry: &Held, span: Span) -> Result<(), CompileError> {
        if let Some(loan) = entry.loan {
            if self.is_arena(loan.root) {
                self.check_arena_store(object, &loan, span)?;
            } else if !object.loans.iter().any(|l| l.reach.is_tied() || matches!(l.root, Root::Param(_))) {
                // An object of unknown origin: it may live longer than any local.
                match loan.root {
                    Root::Param(index) => self.summary.params[index].escapes |= loan.reach.is_tied(),
                    _ => return Err(self.outlives_error(&loan, span)),
                }
            }
            let outlives = |target: &Loan| matches!((target.root, loan.root), (Root::Param(_), Root::Slot(_)));
            if object.loans.iter().any(outlives) {
                return Err(self.outlives_error(&loan, span));
            }
        }
        Ok(())
    }

    fn hold_at(&mut self, target: &Loan, mut entry: Held) {
        if let (Root::Param(_), Some(loan), false) = (target.root, entry.loan, target.reach.is_tied()) {
            let into = Loan { doubt: 0, ..*target };
            let loan = Loan { doubt: 0, ..loan };
            let store = (into, Held { offset: None, loan: Some(loan), ..entry.clone() });
            if loan.ty != UNKNOWN && !self.summary.stores.contains(&store) {
                self.summary.stores.push(store);
            }
        }
        if entry.offset != Some(BEYOND) {
            entry.offset = field_in(target, entry.offset);
        }
        if let Some(loan) = entry.loan.as_mut().filter(|l| l.root == target.root) {
            loan.root = Root::Holder;
        }
        self.state.root_mut(target.root).hold(entry);
    }

    /// Arena memory may be stored only in objects that die no later.
    fn check_arena_store(&self, object: &Val, loan: &Loan, span: Span) -> Result<(), CompileError> {
        let depth = |root: Root| match root {
            Root::Slot(slot) => self.declared.get(&slot).copied().unwrap_or(0),
            Root::Param(_) | Root::Holder => 0,
        };
        let inner = |l: &Loan| depth(l.root) >= depth(loan.root) && !matches!(l.root, Root::Param(_));
        if object.loans.is_empty() || !object.loans.iter().all(inner) {
            return Err(self.arena_store_error(span));
        }
        Ok(())
    }

    /// The borrows of a part that leaves the object. `from` tells where the
    /// part was. If its field is not known, the borrows of all parts count, and
    /// a borrow of the object may lead into this part or into another one.
    /// Pointers to other nodes of a chain are trusted, see `fields.rs`.
    pub(super) fn held_by_part(&self, from: &Loan) -> Vec<Held> {
        let mut out = Vec::new();
        let holder = self.state.root(from.root);
        let nodes = self.trusted_nodes(from);
        for entry in holder.held.iter().filter(|h| may_match(h.offset, from.field)) {
            let entry = Held { offset: None, ..entry.clone() };
            let Some(own) = entry.loan.filter(|_| entry.is_own()) else {
                out.push(entry);
                continue;
            };
            let part = |loan: Loan| Held { loan: Some(loan), ..entry.clone() };
            if !own.reach.is_tied() {
                // Only the caller knows this pointer, whoever holds it now.
                if let root @ Root::Param(_) = self.origin(from.root) {
                    out.push(part(Loan { root, ..own }));
                }
                continue;
            }
            let is_node = own.reach == Reach::Inside && nodes.contains(&own.ty);
            if !is_node && (from.field.is_none() || own.field != from.field) {
                out.push(part(Loan { root: from.root, ..own }));
            }
            if may_match(own.field, from.field) {
                out.push(part(Loan { reach: Reach::Inside, field: None, ..own }));
            }
        }
        if let Root::Param(index) = self.origin(from.root) {
            out.push(from_caller(index));
        }
        out
    }

    /// The root whose object `object` surely points to. The objects of an arena
    /// share one root.
    pub(super) fn exact_root(&self, object: &Val) -> Option<Root> {
        match object.loans.as_slice() {
            [loan] if loan.reach == Reach::Whole && !object.raw && !self.is_arena(loan.root) => Some(loan.root),
            _ => None,
        }
    }
}

/// An object that came from the caller holds plain pointers that only the
/// caller knows. They count as pointers read from this parameter.
pub(super) fn from_caller(param: usize) -> Held {
    let loan = Loan::new(Root::Param(param), Reach::Via, UNKNOWN, None);
    Held { offset: None, ty: ANY, loan: Some(loan), dead: None }
}
