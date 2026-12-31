//! Pointers to a local that gets its owner after they were stored:
//! `list.tail = n; list.head = move n;`.
//!
//! When an `own` field takes over the object of a local, the object stays where
//! it is. So whatever pointed to it is now a borrow of that field, as if it had
//! been read from there. Behind a parameter such a store comes before anybody
//! knows how long the object lives. It is allowed on two conditions:
//!
//! - On every path the local ends by moving into an `own` field of the same
//!   object, or of one that this parameter leads to. A reset of the plain field
//!   does not lift this: another parameter may be the same object, so the
//!   pointer may have been copied through it.
//! - Until then nothing runs that could release or replace a part of the local,
//!   which such a copy may point to as well. Only branches and stores of simple
//!   values are left (`may_wait`).

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::value::{Held, Loan, Owns, Reach, Root, Val};
use super::super::walk::direct_local;
use super::Analyzer;

/// A plain field of the object of a root that points to a local, which may
/// still get an owner: local, root, offset.
pub(super) type Early = (usize, Root, usize);

/// Everything that points to the local, before it moves.
#[derive(Default)]
pub(super) struct Followers {
    slots: Vec<usize>,
    fields: Vec<(Root, usize)>,
}

impl Analyzer<'_> {
    /// `object.field = n`, where the variable `n` owns what it points to.
    pub(super) fn early_store(&self, object: &Val, offset: usize, value: &TExpr) -> Option<Early> {
        let slot = self.owning_pointer(value)?;
        let root = self.exact_root(object).filter(|root| *root != Root::Slot(slot))?;
        let val = self.state.slot(slot);
        let borrows = |h: &Held| match h.loan.map(|l| l.root) {
            // Another local, which may end while the object lives on.
            Some(Root::Slot(other)) => other != slot,
            _ => false,
        };
        let depth = *self.declared.get(&slot)?;
        // The next round of a loop would run before the move.
        let repeats = self.scopes[depth + 1..].iter().any(|scope| scope.is_loop_body);
        let is_alone = val.loans.is_empty() && !val.raw && !val.held.iter().any(borrows);
        (is_alone && !repeats && root != Root::Holder).then_some((slot, root, offset))
    }

    /// Refuses `stmt` if a parameter points to a local without an owner and
    /// more happens here than a simple store.
    pub(super) fn check_wait(&mut self, stmt: &TStmt) {
        let waits = self.state.early.iter().any(|early| matches!(early.1, Root::Param(_)));
        if waits && !self.may_wait(stmt) {
            self.refuse_early(|_| true);
        }
    }

    fn may_wait(&self, stmt: &TStmt) -> bool {
        match stmt {
            TStmt::Block(_) => true,
            TStmt::If { cond, .. } => is_quiet(cond),
            TStmt::StoreField { base, offset, field_ty, value, .. } => {
                let types = self.ctx.types;
                let waits = |slot: usize| self.state.early.iter().any(|early| early.0 == slot);
                if !is_path(base) {
                    false
                } else if !types.tracks(field_ty) {
                    is_quiet(value)
                } else if moved_slot(value).is_some_and(waits) {
                    true
                } else {
                    !types.owns_field(&base.ty, *offset) && (matches!(value.kind, TExprKind::NullLit) || self.is_foreign(value))
                }
            }
            _ => false,
        }
    }

    /// A path from a variable that only leads to objects of the caller.
    fn is_foreign(&self, value: &TExpr) -> bool {
        let mut start = value;
        while let TExprKind::FieldLoad { base, .. } = &start.kind {
            start = base;
        }
        is_path(value)
            && direct_local(start).is_some_and(|slot| {
                let val = self.state.slot(slot);
                val.owns == Owns::No && val.loans.iter().all(|l| matches!(l.root, Root::Param(_)))
            })
    }

    fn owning_pointer(&self, value: &TExpr) -> Option<usize> {
        let slot = moved_slot(value).filter(|_| matches!(value.ty, Type::Pointer(_)))?;
        (self.state.slot(slot).owns == Owns::Yes && !self.hidden.contains_key(&slot)).then_some(slot)
    }

    /// May this parameter hold the borrow for now?
    pub(super) fn is_early(&self, target: &Loan, loan: &Loan) -> bool {
        let is_whole = target.reach == Reach::Whole && loan.reach == Reach::Whole;
        is_whole && self.storing.is_some_and(|(slot, root, _)| loan.root == Root::Slot(slot) && target.root == root)
    }

    /// Takes the pointers to `value` out of the state if `object.field` can
    /// stand for them after the move.
    pub(super) fn followers(&mut self, place: &TExpr, value: &TExpr) -> Result<Followers, CompileError> {
        let Some(owner) = self.owning_pointer(value).filter(|_| is_path(place)) else {
            return Ok(Followers::default());
        };
        let object = self.trial(|this| this.expr(place, &mut Vec::new()))?.val;
        if object.raw || object.loans.is_empty() {
            return Ok(Followers::default());
        }
        let leads = |loan: &Loan| loan.root == Root::Slot(owner) && loan.reach == Reach::Whole;
        let copies = |slot: &usize| {
            let val = self.state.slot(*slot);
            *slot != owner
                && self.slots.types[*slot] == value.ty
                && val.owns == Owns::No
                && !val.raw
                && val.dead.is_none()
                && val.single_loan().is_some_and(|l| leads(&l))
        };
        let slots = (0..self.slots.types.len()).filter(copies).collect();

        // `old.next = move n` with `old = list.tail` counts as well: whatever the
        // list leads to is what `list.tail = old.next` may hold.
        let is_here = |early: &Early| early.0 == owner && object.loans.iter().all(|l| l.root == early.1);
        let early: Vec<Early> = self.state.early.iter().copied().filter(is_here).collect();
        let mut fields = Vec::new();
        for (_, root, offset) in early {
            let is_it = |h: &Held| h.offset == Some(offset) && h.dead.is_none() && h.loan.as_ref().is_some_and(leads);
            if self.state.root(root).held.iter().any(is_it) {
                self.drop_held(root, is_it);
                fields.push((root, offset));
            }
            self.state.early.remove(&(owner, root, offset));
        }
        Ok(Followers { slots, fields })
    }

    /// The object lies in `place.field` now.
    pub(super) fn follow(&mut self, found: Followers, field: TExpr, span: Span) -> Result<(), CompileError> {
        if found.slots.is_empty() && found.fields.is_empty() {
            return Ok(());
        }
        let mut setup = Vec::new();
        let seen = self.expr(&field, &mut setup)?.val;
        debug_assert!(setup.is_empty(), "a path has no setup");
        for slot in found.slots {
            let id = self.fresh_id();
            self.state.set(slot, Val { id, ..seen.clone() });
        }
        for (root, offset) in found.fields {
            let Some(ty) = self.type_of(root).map(|ty| self.ctx.types.id(ty)) else { continue };
            let object = Val::borrowed(vec![Loan::new(root, Reach::Whole, ty, None)]);
            self.hold_value(&object, Some(offset), &field.ty, &seen, &[], span)?;
        }
        Ok(())
    }

    /// The object of this local ends in another way, or leaves its variable.
    pub(super) fn end_early(&mut self, slot: usize) {
        if self.state.early.iter().any(|early| early.0 == slot) {
            self.refuse_early(|early| early.0 == slot);
            self.state.early.retain(|early| early.0 != slot);
        }
    }

    /// Refuses the stores that still wait for an owner.
    pub(super) fn refuse_early(&mut self, ends: impl Fn(&Early) -> bool) {
        let found = self.state.early.iter().find(|early| matches!(early.1, Root::Param(_)) && ends(early));
        let Some(early) = found.filter(|_| self.unowned.is_none()) else { return };
        let span = self.early_spans[early];
        let loan = Loan::new(Root::Slot(early.0), Reach::Whole, self.ctx.types.id(&self.slots.types[early.0]), None);
        self.unowned = Some(self.outlives_error(&loan, span));
    }
}

/// The variable in `n` and `move n`.
fn moved_slot(value: &TExpr) -> Option<usize> {
    match value.kind {
        TExprKind::Move { slot } => Some(slot),
        _ => direct_local(value),
    }
}

/// Computes without calls, so it neither allocates nor frees.
fn is_quiet(expr: &TExpr) -> bool {
    match &expr.kind {
        TExprKind::Unary { expr, .. } | TExprKind::Cast { expr, .. } => is_quiet(expr),
        TExprKind::Binary { lhs, rhs, .. } => expr.ty != Type::Str && is_quiet(lhs) && is_quiet(rhs),
        TExprKind::IntLit(_) | TExprKind::FloatLit(_) | TExprKind::BoolLit(_) | TExprKind::NullLit => true,
        _ => is_path(expr),
    }
}

/// Only variables and fields: reading it again changes nothing.
fn is_path(place: &TExpr) -> bool {
    match &place.kind {
        TExprKind::FieldLoad { base, .. } => matches!(base.ty, Type::Pointer(_)) && is_path(base),
        _ => direct_local(place).is_some(),
    }
}
