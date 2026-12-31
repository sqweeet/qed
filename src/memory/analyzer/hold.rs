//! Borrows kept in the plain fields of objects.
//!
//! An object remembers them in `Val::held`. Borrows of the object itself have
//! the root `Holder`, so they stay true when the object gets another owner.

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::Type;

use super::super::part::Within;
use super::super::release::Move;
use super::super::spot::Fresh;
use super::super::types::{TyId, UNKNOWN};
use super::super::value::{Held, Loan, Reach, Root, Val, BEYOND};

use super::within::within;
use super::Analyzer;

impl Analyzer<'_> {
    /// The borrows of `value` in a field of type `ty`. Those of a value struct
    /// go to the fields of the struct that can hold them.
    pub(super) fn held(&self, offset: Option<usize>, ty: &Type, value: &Val) -> Vec<Held> {
        let entry = |offset, ty: &Type, loan| Held::new(offset, self.ctx.types.id(ty), loan);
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
    /// `object` points to. Rejects borrows the object may outlive. `own` tells
    /// where in this object the value points, see `own_loans`.
    pub(super) fn hold_in(
        &mut self,
        object: &Val,
        offset: Option<usize>,
        ty: &Type,
        value: &Val,
        own: &[Loan],
        span: Span,
    ) -> Result<(), CompileError> {
        self.check_alive(value, span)?;
        if let (Some(root), Some(at)) = (self.exact_root(object), offset) {
            // A direct store replaces what the field held before.
            for (rel, _) in self.ctx.types.leaves(ty) {
                self.replace_field(root, at + rel);
                self.refresh_pieces(root, at + rel);
            }
        }
        if let Some(at) = offset {
            for (rel, leaf) in self.ctx.types.leaves(ty) {
                self.refresh(object, at + rel);
                if value.raw {
                    self.hold_ownerless(object, at + rel, self.ctx.types.id(&leaf));
                }
            }
        }
        self.hold_value(object, offset, ty, value, own, span)
    }

    /// Something behind a parameter gets an object that nobody owns. It is
    /// behind the parameter from now on, like the ones that were there before.
    fn hold_ownerless(&mut self, object: &Val, offset: usize, ty: TyId) {
        for target in object.loans.iter().filter(|l| matches!(l.root, Root::Param(_))) {
            let offset = self.field_in(target, Some(offset));
            let loan = Loan::new(Root::Holder, Reach::Via, ty, offset);
            self.state.root_mut(target.root).hold(Held::new(offset, ty, loan));
        }
    }

    /// Adds the borrows of `value` to those the object holds already.
    pub(super) fn hold_value(
        &mut self,
        object: &Val,
        offset: Option<usize>,
        ty: &Type,
        value: &Val,
        own: &[Loan],
        span: Span,
    ) -> Result<(), CompileError> {
        self.note_origin(object, value, ty);
        let place = object.single_loan().filter(|_| !own.is_empty());
        for entry in self.held(offset, ty, value) {
            match place.filter(|p| entry.loan.is_some_and(|l| l.root == p.root)) {
                Some(place) => {
                    for loan in own {
                        let within = Some(Within { ty: place.ty, offset: entry.offset, loan: *loan });
                        self.hold_entry(object, Held { within, ..entry.clone() }, span)?;
                    }
                }
                None => self.hold_entry(object, entry, span)?,
            }
        }
        // The value may have been moved here without an owner. Its own borrows
        // are behind this field then. What it borrowed from itself is unknown
        // from now on. A copied pointer may lead to such an object as well.
        let copied = self.copied_behind(value);
        for entry in value.held.iter().filter(|h| !h.is_own()).chain(&copied) {
            if entry.itself && entry.ty == self.ctx.types.id(ty) {
                self.hold_entry(object, Held { offset, itself: false, ..entry.clone() }, span)?;
                continue;
            }
            self.check_hold(object, entry, span)?;
            for target in &object.loans {
                let target = if target.reach.is_tied() { *target } else { Loan { reach: Reach::Beyond, ..*target } };
                self.hold_at(&target, 0, Held { offset: Some(BEYOND), ..entry.clone() });
            }
        }
        Ok(())
    }

    /// The field at `offset` gets a new value: what the old one held is gone.
    pub(super) fn replace_field(&mut self, root: Root, offset: usize) {
        let ty = self.type_of(root).map(|ty| self.ctx.types.id(ty)).filter(|ty| !self.ctx.types.is_link(*ty));
        self.drop_held(root, |h| {
            // Entries that came along with the object may only know the type.
            let same = h.at.is_some_and(|at| Some(at.ty) == ty && at.offset == offset);
            h.offset == Some(offset) || same
        });
        if let Root::Param(index) = root {
            self.state.replaced.retain(|f| f.param != index || f.part.is_none_or(|part| part.field() != Some(offset)));
            self.state.replaced.insert(Fresh { param: index, part: None, offset });
            self.state.kept.retain(|(param, field, _)| (*param, *field) != (index, offset));
            let super::super::state::State { dropped, cut, cut_via, .. } = &mut self.state;
            let direct = dropped.iter_mut().chain(cut).filter(|((param, _), _)| *param == index).map(|(_, fresh)| fresh);
            let via = cut_via.iter_mut().filter(|((param, _), _)| *param == index).map(|(_, fresh)| fresh);
            direct.chain(via).for_each(|fresh| {
                fresh.insert(offset);
            });
        }
    }

    /// The object gets a part of type `ty`, and the borrows that the part holds.
    pub(super) fn hold_part(
        &mut self,
        object: &Val,
        (field, ty): (Option<usize>, TyId),
        held: &[Held],
        span: Span,
    ) -> Result<(), CompileError> {
        for entry in held {
            let at = self.ctx.types.spot_in(entry, ty);
            let entry = Held { offset: field, at, within: within(entry, ty), only: 0, ..entry.clone() };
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
            // The object borrows from itself, whatever it is a part of.
            let within = match target.reach {
                _ if self.is_arena(target.root) => None,
                Reach::Inside => within(&entry, target.ty),
                _ => entry.within,
            };
            self.hold_at(target, object.id, Held { loan: Some(outside(target, &own)), within, ..entry.clone() });
        }
        Ok(())
    }

    pub(super) fn hold_entry(&mut self, object: &Val, entry: Held, span: Span) -> Result<(), CompileError> {
        self.check_hold(object, &entry, span)?;
        for target in &object.loans {
            let is_own = entry.loan.is_some_and(|l| self.is_behind_itself(target, &l));
            let root = if is_own { self.holder_root(target.root) } else { target.root };
            self.hold_at(&Loan { root, ..*target }, object.id, entry.clone());
        }
        Ok(())
    }

    /// The object must not outlive what it borrows.
    fn check_hold(&mut self, object: &Val, entry: &Held, span: Span) -> Result<(), CompileError> {
        let of = entry.loan.filter(|l| l.reach.is_tied() && matches!(l.root, Root::Slot(_)));
        let inner = of.and_then(|l| self.state.root(l.root).held.iter().find_map(|h| h.dead.clone()));
        let Some(dead) = entry.dead.clone().or(inner) else { return self.check_life(object, entry, span) };
        // Whoever else can find it there would take it as valid.
        let is_seen = object.loans.iter().any(|l| matches!(l.root, Root::Param(_)));
        if is_seen || !self.is_null_field(object) && !self.stays_behind(object, entry) {
            self.lend_at(dead.span);
            return Err(self.dead_error("a value stored in this object", &dead, span));
        }
        self.check_life(object, entry, span)
    }

    fn check_life(&mut self, object: &Val, entry: &Held, span: Span) -> Result<(), CompileError> {
        if let Some(loan) = entry.loan {
            if self.is_arena(loan.root) {
                self.check_arena_store(object, &loan, span)?;
            } else if !self.is_null_field(object)
                && !self.stays_behind(object, entry)
            {
                // An object of unknown origin: it may live longer than any local.
                match loan.root {
                    Root::Param(index) => self.summary.params[index].escapes |= loan.reach.is_tied(),
                    _ => {
                        // It may be a local that moved into a plain field. The
                        // next attempt lends it and knows how long it lives.
                        self.plain_moves.clone().into_iter().for_each(|at| self.lend_at(at));
                        return Err(self.outlives_error(&loan, span));
                    }
                }
            }
            for target in &object.loans {
                match (target.root, loan.root) {
                    (Root::Param(index), Root::Slot(_)) if self.is_behind_itself(target, &loan) => {
                        self.summary.params[index].links = true;
                    }
                    (Root::Param(_), Root::Slot(_)) => return Err(self.outlives_error(&loan, span)),
                    _ => {}
                }
            }
        }
        Ok(())
    }

    pub(super) fn hold_at(&mut self, target: &Loan, object: u32, mut entry: Held) {
        if !target.reach.is_tied() && self.ctx.types.is_link(target.ty) {
            // The root does not know the node, but `prev` is `prev` in any of them.
            entry.at = self.ctx.types.spot_in(&entry, target.ty);
        }
        if let (Root::Param(_), Some(loan), false) = (target.root, entry.loan, target.reach.is_tied()) {
            let into = Loan { doubt: 0, ..*target };
            let loan = Loan { doubt: 0, ..loan };
            let store = (into, Held { offset: None, loan: Some(loan), ..entry.clone() }.without_ids());
            if loan.ty == UNKNOWN {
                self.note_move(into, entry.offset, &loan);
            } else if !self.summary.stores.contains(&store) {
                self.summary.stores.push(store);
            }
        }
        entry.at = self.spot_at(target, &entry, object);
        if let Some(spot) = entry.at.filter(|_| target.reach.is_tied()) {
            self.loops.iter_mut().for_each(|l| _ = l.stores.insert(spot));
        }
        if entry.offset != Some(BEYOND) {
            entry.offset = self.field_in(target, entry.offset);
        }
        if let Some(loan) = entry.loan.as_mut().filter(|l| l.root == target.root) {
            loan.root = Root::Holder;
        }
        self.state.root_mut(target.root).hold(entry);
    }

    /// The object at `into` owns something that came from a parameter.
    pub(super) fn note_move(&mut self, into: Loan, offset: Option<usize>, loan: &Loan) {
        let from = if loan.root == Root::Holder { into.root } else { loan.root };
        if let Root::Param(from) = from {
            self.summary.moves.insert(Move { from, into, offset });
        }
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

    /// The root whose object `object` surely points to. The objects of an arena
    /// share one root.
    pub(super) fn exact_root(&self, object: &Val) -> Option<Root> {
        let loan = object.single_loan().filter(|l| l.reach == Reach::Whole)?;
        (!object.raw && !self.is_arena(loan.root)).then_some(loan.root)
    }
}

/// An object that came from the caller holds plain pointers that only the
/// caller knows. They count as pointers read from this parameter.
pub(super) fn from_caller(param: usize) -> Held {
    let loan = Loan::new(Root::Param(param), Reach::Via, UNKNOWN, None);
    Held::new(None, UNKNOWN, loan)
}
