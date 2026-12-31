//! Objects that nobody owns, reached through a plain field. What such an object
//! borrows is noted at the local or parameter whose field leads there, and every
//! copy of the pointer has to bring it along.

use std::rc::Rc;

use super::super::types::{TyId, ANY, HIDDEN, UNKNOWN};
use super::super::value::{may_match, Held, Loan, Reach, Root, Val, BEYOND};
use super::hold::from_caller;
use super::Analyzer;

impl Analyzer<'_> {
    /// An object that a plain pointer led to gets an owner. What it borrows was
    /// noted at the holder of that pointer, and goes with the object now.
    pub(super) fn held_behind(&self, val: &Val) -> Vec<Held> {
        let mut out = Vec::new();
        for loan in val.loans.iter().filter(|l| !l.reach.is_tied()) {
            if let Root::Param(index) = loan.root {
                out.push(from_caller(index));
            }
            self.behind(loan, &mut out);
        }
        out.iter_mut().for_each(|entry| entry.offset = None);
        out
    }

    /// A pointer to an object without an owner is copied. What this object
    /// borrows was noted at the local whose plain field leads there, and the
    /// copy has to know it as well. A caller finds that out for its arguments.
    pub(super) fn copied_behind(&self, val: &Val) -> Vec<Held> {
        let mut out = self.all_behind(val);
        out.iter_mut().for_each(|entry| entry.offset = Some(BEYOND));
        out
    }

    fn all_behind(&self, val: &Val) -> Vec<Held> {
        let mut out = Vec::new();
        for loan in val.loans.iter().filter(|l| !l.reach.is_tied() && matches!(l.root, Root::Slot(_))) {
            if !self.is_nowhere(loan) {
                let from = out.len();
                self.behind(loan, &mut out);
                let types = self.ctx.types.pointers_behind(loan.ty);
                let is_there = |h: &Held| h.ty == UNKNOWN || types.iter().any(|ty| self.related(h.ty, *ty));
                let found = out.split_off(from);
                out.extend(found.into_iter().filter(is_there));
            }
        }
        out
    }

    /// The same for a value that nobody holds: it borrows all of that itself.
    pub(super) fn borrow_behind(&self, val: &mut Val, ty: TyId) {
        let own = val.loans.clone();
        for entry in self.all_behind(val) {
            if let Some(loan) = entry.loan {
                let is_itself = entry.offset != Some(BEYOND) && own.iter().any(|l| *l == loan);
                val.add_loan(if is_itself { loan } else { self.hidden(loan, ty) });
            }
            if val.dead.is_none() {
                val.dead = entry.dead;
            }
        }
    }

    /// A value of type `ty` borrows this through something that it leads to, not
    /// itself. All that is loaded from the value may do the same.
    pub(super) fn hidden(&self, loan: Loan, ty: TyId) -> Loan {
        if !loan.reach.is_tied() {
            return if loan.ty == UNKNOWN { Loan { ty, ..loan } } else { loan };
        }
        let reach = if loan.reach == Reach::Whole { Reach::Inside } else { loan.reach };
        let is_clear = loan.ty != UNKNOWN && !self.related(loan.ty, ty);
        Loan { reach, ty: if is_clear { loan.ty } else { HIDDEN }, ..loan }
    }

    /// What `val`, of type `from`, borrows through others stays with a value
    /// of type `ty` that is loaded from it.
    pub(super) fn inherit(&self, val: &Val, from: TyId, ty: TyId, out: &mut Val) {
        for loan in val.loans.iter().filter(|l| l.reach.is_tied() && !self.is_arena(l.root)) {
            let is_hidden = loan.ty == HIDDEN || !self.related(loan.ty, from);
            let leads = || self.related(loan.ty, ty) || self.ctx.types.may_lead_to(ty, |t| self.related(loan.ty, t));
            if is_hidden && leads() {
                out.add_loan(self.hidden(*loan, ty));
            }
        }
    }

    /// The local `root` is about to end. Copies of its plain pointers stay.
    pub(super) fn leave_behind(&mut self, root: Root) {
        let leads = |val: &Val| val.loans.iter().any(|l| l.root == root && !l.reach.is_tied());
        for slot in 0..self.slots.types.len() {
            if Root::Slot(slot) != root && leads(&self.state.slot(slot)) {
                let mut val = Val::clone(&self.state.slot(slot));
                self.borrow_behind(&mut val, self.ctx.types.id(&self.slots.types[slot]));
                self.state.set(slot, val);
            }
        }
        for index in 0..self.pending.len() {
            if leads(&self.pending[index].val) {
                let mut val = Val::clone(&self.pending[index].val);
                self.borrow_behind(&mut val, ANY);
                self.pending[index].val = Rc::new(val);
            }
        }
    }

    fn behind(&self, loan: &Loan, out: &mut Vec<Held>) {
        let held = &self.state.root(loan.root).held;
        for entry in held.iter().filter(|h| h.offset == Some(BEYOND) || may_match(h.offset, loan.field)) {
            let offset = entry.offset.filter(|at| *at == BEYOND);
            let mut entry = Held { offset, within: None, at: None, ..entry.clone().without_ids() };
            if let Some(own) = entry.loan.as_mut().filter(|own| own.root == Root::Holder) {
                own.root = loan.root;
            }
            out.push(entry);
        }
    }
}
