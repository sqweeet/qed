//! Objects that lose a part: which borrows inside them end, and what a caller
//! has to know about it.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::super::part::Harm;
use super::super::release::Loss;
use super::super::state::{add_drop, Ending, Except, Fate, Field};
use super::super::summary::Summary;
use super::super::types::{TyId, Types, UNKNOWN};
use super::super::value::{Cause, Dead, Held, Loan, Reach, Root, Val};
use super::mapping::Args;
use super::Analyzer;

/// An object that belongs to the root lost something.
struct Lost<'t> {
    root: Root,
    loss: Loss,
    fresh: &'t BTreeSet<usize>,
    /// `Val::id` of that object if the root may have others like it.
    only: u32,
    /// The lost value may be in the root again, inside another object.
    back: bool,
    table: &'t Types<'t>,
}

impl Ending for Lost<'_> {
    /// `Released` ends borrows that are not inside a part.
    fn loan(&self, _: &Loan) -> Fate {
        Fate::Keep
    }

    fn entry(&self, place: Root, held: &Held) -> Fate {
        match &held.within {
            Some(within) if place == self.root && held.is_own() => {
                // What has left is known in its new place, see `held_by_part`.
                if !self.back && self.table.leaves_target(within, &self.loss) {
                    return Fate::Keep;
                }
                // The new value of a field says nothing about the old one, which
                // another object of the root may have now.
                let nothing = BTreeSet::new();
                let is_kept = self.back && self.table.moves_place(within, &self.loss);
                let fresh = if is_kept { &nothing } else { self.fresh };
                match self.table.harm(within, false, (&self.loss, fresh)) {
                    Harm::Broken if self.only != 0 => Fate::EndIn(self.only),
                    Harm::Broken => Fate::End,
                    _ => Fate::Keep,
                }
            }
            _ => Fate::Keep,
        }
    }
}

impl Analyzer<'_> {
    /// `field` of `object` loses its value of type `part`.
    pub(super) fn lose(
        &mut self,
        object: &Val,
        (owner, field): (&Type, Option<usize>),
        part: &Type,
        cause: Cause,
        span: Span,
    ) {
        let (owner, part) = (self.ctx.types.id(owner), self.ctx.types.id(part));
        let moved = cause == Cause::Taken;
        let fresh = BTreeSet::new();
        for loan in &object.loans {
            let chain = self.trusted_nodes(&loan.part(field, part)).contains(&part);
            let outer = loan.reach == Reach::Whole;
            let loss = Loss { owner, field, part, moved, chain, outer, out: false };
            if !loan.reach.is_tied() {
                self.note_lost_via(loan.root, (&loss, &fresh));
                continue;
            }
            self.lose_at(loan.root, (loss, &fresh), (only_object(object, loan), false), cause, span);
            if !moved {
                self.note_freed(&self.callers(loan.root), part);
            }
        }
    }

    fn lose_at(
        &mut self,
        root: Root,
        (loss, fresh): (Loss, &BTreeSet<usize>),
        (only, back): (u32, bool),
        cause: Cause,
        span: Span,
    ) {
        self.note_lost(root, loss, fresh);
        let dead = Rc::new(Dead { owner: self.root_name(root), cause, span });
        self.end_loans(&Lost { root, loss, fresh, only, back, table: self.ctx.types }, &dead, Except::default());
    }

    fn note_lost(&mut self, root: Root, loss: Loss, fresh: &BTreeSet<usize>) {
        let direct = self.origin(root);
        for index in self.callers(root) {
            let loss = if direct == Root::Param(index) { loss } else { Loss { outer: false, out: true, ..loss } };
            add_drop(&mut self.summary.params[index].losses, loss, fresh);
        }
    }

    fn note_lost_via(&mut self, root: Root, (loss, fresh): (&Loss, &BTreeSet<usize>)) {
        if let Root::Param(index) = root {
            add_drop(&mut self.summary.params[index].losses_via, Loss { outer: false, ..*loss }, fresh);
        }
    }

    /// Every node that `field` of the root's object owned is freed.
    pub(super) fn lose_chain(&mut self, (root, field): Field, fresh: &BTreeSet<usize>, cause: Cause, span: Span) {
        let Some(owner) = self.type_of(root).cloned() else { return };
        let Some(loss) = self.chain_loss(&owner, field, true) else { return };
        if let Root::Param(_) = root {
            // `ParamEffect::drops` tells the caller.
            let dead = Rc::new(Dead { owner: self.root_name(root), cause, span });
            let lost = Lost { root, loss, fresh, only: 0, back: true, table: self.ctx.types };
            return self.end_loans(&lost, &dead, Except::default());
        }
        self.lose_at(root, (loss, fresh), (0, true), cause, span);
    }

    fn chain_loss(&self, object: &Type, field: usize, outer: bool) -> Option<Loss> {
        let part = self.ctx.types.field_type(object, Some(field))?;
        let owner = self.ctx.types.id(object);
        Some(Loss { owner, field: Some(field), part, moved: false, chain: false, outer, out: false })
    }

    /// The object from which `buffer[i]` takes an element, and its type.
    pub(super) fn buffer_owner<'e>(&self, element: &'e TExpr) -> Option<(&'e TExpr, usize)> {
        match &element.kind {
            TExprKind::Cast { expr, .. } => self.buffer_owner(expr),
            TExprKind::IndexLoad { base, .. } => match &base.kind {
                TExprKind::FieldLoad { base, offset, .. } => Some((&**base, *offset)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Parameters whose objects the root holds now.
    pub(super) fn callers(&self, root: Root) -> Vec<usize> {
        let mut out = match root {
            Root::Slot(_) => came_from(&self.state.root(root).held),
            _ => Vec::new(),
        };
        if let Root::Param(index) = self.origin(root) {
            out.push(index);
        }
        out
    }

    fn note_freed(&mut self, params: &[usize], ty: TyId) {
        for index in params {
            self.summary.params[*index].frees.insert(ty);
        }
    }

    /// The value of the slot is freed. It may have come out of a parameter.
    pub(super) fn note_slot_freed(&mut self, slot: usize) {
        if self.state.slot(slot).is_owned() {
            let ty = self.ctx.types.id(&self.slots.types[slot]);
            self.note_freed(&self.callers(Root::Slot(slot)), ty);
        }
    }

    /// The same for a value that is in no slot.
    pub(super) fn note_value_freed(&mut self, val: &Val, ty: &Type) {
        self.note_freed(&came_from(&val.held), self.ctx.types.id(ty));
    }

    /// Objects inside the arguments that the callee took apart or freed.
    /// `behind`: where plain pointers in the arguments led it.
    pub(super) fn call_losses(&mut self, summary: &Summary, args: &Args, behind: &[(usize, Root)], span: Span) {
        for (index, (effect, val)) in summary.params.iter().zip(&args.vals).enumerate() {
            let is_exact = self.exact_root(val).is_some();
            // Two arguments may belong to one root.
            let back = effect.escapes || summary.moves.iter().any(|m| m.from == index);
            for loan in &val.loans {
                if !loan.reach.is_tied() {
                    effect.losses.iter().for_each(|loss| self.note_lost_via(loan.root, loss));
                    effect.losses_via.iter().for_each(|loss| self.note_lost_via(loan.root, loss));
                    continue;
                }
                effect.losses_via.iter().for_each(|loss| self.note_lost_via(self.origin(loan.root), loss));
                let only = only_object(val, loan);
                for (loss, fresh) in &effect.losses {
                    let outer = loss.outer && loan.reach == Reach::Whole;
                    let loss = Loss { outer, ..*loss };
                    if loss.out && !summary.puts_back(index) {
                        self.note_lost(loan.root, loss, fresh);
                    } else {
                        self.lose_at(loan.root, (Loss { out: false, ..loss }, fresh), (only, back), Cause::Changed, span);
                    }
                }
                for (field, fresh) in effect.drops.iter().chain(&effect.cuts).filter(|_| !is_exact) {
                    let outer = loan.reach == Reach::Whole;
                    if let Some(loss) = self.chain_loss(&args.sources[index].ty, *field, outer) {
                        self.lose_at(loan.root, (loss, fresh), (only, back), Cause::Changed, span);
                    }
                }
                let callers = self.callers(loan.root);
                effect.frees.iter().for_each(|ty| self.note_freed(&callers, *ty));
            }
            for (_, root) in behind.iter().filter(|(i, _)| *i == index) {
                for (loss, fresh) in &effect.losses_via {
                    self.lose_at(*root, (*loss, fresh), (0, true), Cause::Changed, span);
                }
            }
            if val.is_owned() {
                let callers = came_from(&val.held);
                effect.frees.iter().for_each(|ty| self.note_freed(&callers, *ty));
                for index in callers {
                    for (loss, fresh) in &effect.losses {
                        add_drop(&mut self.summary.params[index].losses, Loss { outer: false, out: true, ..*loss }, fresh);
                    }
                }
            }
        }
    }
}

/// The id of an object that the root may have many of.
pub(super) fn only_object(object: &Val, loan: &Loan) -> u32 {
    if loan.reach == Reach::Whole { 0 } else { object.id }
}

/// Parameters that some part of the value came from, see `from_caller`.
fn came_from(held: &[Held]) -> Vec<usize> {
    let unknown = held.iter().filter_map(|h| h.loan).filter(|l| l.ty == UNKNOWN);
    let mut out: Vec<usize> = unknown
        .filter_map(|l| match l.root {
            Root::Param(index) => Some(index),
            _ => None,
        })
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}
