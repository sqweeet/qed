//! `for x in v { x.field = ...; }` gives a plain field of every element a new
//! value, so the borrows that were there before are gone.

use crate::sema::ir::{TExprKind, TStmt};

use super::super::spot::{Fresh, Inner, Spot};
use super::super::types::{TyId, UNKNOWN};
use super::super::value::{Held, Loan, Reach, Root, Val, BEYOND};
use super::super::walk::direct_local;
use super::loops::LoopExits;
use super::Analyzer;

/// Slots of a loop over the elements of a `Vec`.
pub(super) struct Visit {
    container: usize,
    pub element: usize,
}

/// A field that has a new value in all elements after a loop.
pub(super) struct Cleared {
    container: Val,
    field: (TyId, usize),
    /// What the loop itself stored there.
    kept: Vec<Held>,
}

impl Analyzer<'_> {
    /// Sema makes `x = __qed_for_data[__qed_for_idx]` the first statement of the body.
    /// `Vec` must not change during such a loop, so each element has its turn.
    pub(super) fn visits(&self, body: &[TStmt]) -> Option<Visit> {
        let TStmt::StoreLocal { slot, value, .. } = body.first()? else { return None };
        let TExprKind::IndexLoad { base, index, .. } = &value.kind else { return None };
        // Only generated code has two expressions in one place, so variables of
        // the program with these names do not count.
        if base.span != index.span {
            return None;
        }
        let data = direct_local(base).filter(|slot| self.slots.names[*slot] == "__qed_for_data")?;
        let container = (0..data).rev().find(|slot| self.slots.names[*slot] == "__qed_for_iter")?;
        Some(Visit { container, element: *slot })
    }

    /// Fields that every pass gives a new value. The state is the one after the
    /// body.
    pub(super) fn cleared_by(&self, visit: &Visit, exits: &LoopExits) -> Vec<Cleared> {
        let container = self.state.slot(visit.container);
        if !exits.breaks.is_empty() || !self.state.live || container.dead.is_some() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (_, ty, offset) in self.state.reset.iter().filter(|(id, ..)| *id == exits.element) {
            // A borrow may have gone into an element that had its turn before.
            let is_same = |s: &Spot| (s.ty, s.offset) == (*ty, *offset);
            if exits.stores.iter().any(|s| is_same(s) && s.object != exits.element) {
                continue;
            }
            let mine = Spot { ty: *ty, offset: *offset, object: exits.element };
            let mut kept = Vec::new();
            for loan in &container.loans {
                let held = &self.state.root(loan.root).held;
                kept.extend(held.iter().filter(|h| h.at == Some(mine)).map(|h| h.clone().without_ids()));
            }
            // The next pass may end what this one stored.
            if !kept.is_empty() && exits.ended.iter().any(is_same) {
                continue;
            }
            out.push(Cleared { container: Val::clone(&container), field: (*ty, *offset), kept });
        }
        out
    }

    /// Applies this at the end of the block around the loop, where the paths
    /// without any element have joined.
    pub(super) fn apply_cleared(&mut self) {
        for Cleared { container, field, kept } in std::mem::take(&mut self.cleared) {
            self.clear_elements(&container, field, &kept);
        }
    }

    pub(super) fn clear_elements(&mut self, container: &Val, (ty, offset): (TyId, usize), kept: &[Held]) {
        let types = self.ctx.types;
        let known = container.single_loan().filter(|l| !container.raw && !self.is_arena(l.root));
        let Some(loan) = known else { return };
        // Nothing else of this type may be in the same place.
        let field = match (loan.reach, loan.field, self.type_of(loan.root)) {
            (Reach::Whole, ..) => None,
            (Reach::Inside, Some(field), Some(owner)) if types.is_only_one(owner, field, loan.ty) => Some(field),
            _ => return,
        };
        if !types.is_element(loan.ty, ty) {
            return;
        }
        self.drop_held(loan.root, |h| {
            let is_here = field.is_none() && h.offset != Some(BEYOND) || field.is_some() && h.offset == field;
            let is_field = h.at.is_some_and(|at| (at.ty, at.offset) == (ty, offset));
            is_here && is_field && !kept.contains(&h.clone().without_ids())
        });
        if let Root::Param(param) = loan.root {
            if !self.is_out(param) {
                self.state.replaced.insert(Fresh { param, part: Some(Inner::Each(field, ty)), offset });
            }
        }
    }

    /// Is something that came out of the parameter still around? It may go back
    /// with its old borrows.
    fn is_out(&self, param: usize) -> bool {
        let came = |root: Root, val: &Val| {
            let from = |l: Loan| if l.root == Root::Holder { root } else { l.root };
            val.held.iter().filter_map(|h| h.loan).any(|l| l.ty == UNKNOWN && from(l) == Root::Param(param))
        };
        self.state.roots().any(|(root, val)| came(root, val)) || self.pending.iter().any(|p| came(Root::Holder, &p.val))
    }
}
