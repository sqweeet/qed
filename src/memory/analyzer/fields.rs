//! Chains of nodes in `own` fields: when all of one is freed, and when a field
//! is known to be empty.
//!
//! The nodes of a list or a tree point at each other. If one node was moved out
//! of the chain, nobody knows which plain pointers led to that node, so they
//! are trusted. If the whole chain is freed, they all end.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::BinOp;

use super::super::release::Release;
use super::super::state::{add_drop, Ending, Except, Fate, Field};
use super::super::summary::Summary;
use super::super::types::{TyId, ANY};
use super::super::value::{Cause, Dead, Held, Loan, Reach, Root, Val, BEYOND};
use super::super::walk::each_expr;
use super::mapping::Args;
use super::Analyzer;

/// Stands for every field of the root.
const ANY_FIELD: usize = usize::MAX;

/// `Val::taken` of an argument that the function owns. Only the caller knows
/// which field held it.
pub(super) fn whole_param(index: usize) -> Field {
    (Root::Param(index), ANY_FIELD)
}

/// Every node that `field` of the root's object owned is freed.
struct ChainGone<'f> {
    root: Root,
    field: usize,
    nodes: Vec<TyId>,
    /// Plain fields that got a new value since, or were reset on every path
    /// that freed the chain.
    fresh: &'f BTreeSet<usize>,
}

impl Ending for ChainGone<'_> {
    /// `Released` ends borrows that are not stored anywhere.
    fn loan(&self, _: &Loan) -> Fate {
        Fate::Keep
    }

    fn entry(&self, place: Root, held: &Held) -> Fate {
        let concerned = held.is_own() && held.within.is_none() && place == self.root;
        let Some(loan) = held.loan.filter(|_| concerned) else { return Fate::Keep };
        let inside = matches!(loan.reach, Reach::Inside | Reach::Cells) && loan.field == Some(self.field);
        // Pointers inside the chain are freed with it, and an object behind a
        // plain pointer is most likely one of its nodes.
        let is_gone = |at: usize| at == self.field || at == BEYOND || self.fresh.contains(&at);
        let stays = !held.offset.is_some_and(is_gone);
        if inside && stays && self.nodes.contains(&loan.ty) { Fate::End } else { Fate::Keep }
    }
}

impl Analyzer<'_> {
    /// The field gets a new value. Returns false if it was empty, so that
    /// nothing is released.
    pub(super) fn overwrite(&mut self, object: &Val, (source, offset): (&TExpr, usize), with_null: bool, span: Span) -> bool {
        let Some(root) = self.exact_root(object) else {
            self.some_chain_gone(object, (source, offset), &BTreeSet::new(), span);
            self.state.empty.clear();
            return true;
        };
        let field = (root, offset);
        let was_empty = self.state.empty.contains(&field);
        if !was_empty {
            self.chain_gone(field, &BTreeSet::new(), Cause::Changed, span);
        }
        if matches!(root, Root::Param(_)) {
            // Two parameters may be the same object.
            self.state.empty.retain(|(other, at)| *at != offset || !matches!(other, Root::Param(_)));
        }
        self.state.split.remove(&field);
        if with_null {
            self.state.empty.insert(field);
        } else {
            self.state.empty.remove(&field);
        }
        !was_empty
    }

    /// Ends the pointers into the chain of a field, unless a part of it lives
    /// on somewhere else.
    pub(super) fn chain_gone(&mut self, (root, field): Field, fresh: &BTreeSet<usize>, cause: Cause, span: Span) {
        let nodes = self.trusted_nodes(&Loan::new(root, Reach::Inside, ANY, Some(field)));
        if nodes.is_empty() || [field, ANY_FIELD].iter().any(|f| self.state.split.contains(&(root, *f))) {
            return;
        }
        if let Root::Param(param) = root {
            let replaced = self.state.replaced.iter().filter(|f| f.param == param && f.part.is_none()).map(|f| f.offset);
            let known = replaced.chain(fresh.iter().copied()).collect();
            add_drop(&mut self.state.dropped, (param, field), &known);
            let doubt = self.doubt_of(Release { param, via: false, field: Some(field), chain: true });
            self.doubt_nodes(root, &nodes, doubt, span);
        }
        self.lose_chain((root, field), fresh, cause, span);
        let dead = Rc::new(Dead { owner: self.root_name(root), cause, span });
        self.end_loans(&ChainGone { root, field, nodes, fresh }, &dead, Except::default());
    }

    /// The value of the field, or a part of it, moves away. The result is the
    /// field if everything in it moves.
    pub(super) fn note_taken(&mut self, object: &Val, offset: usize) -> Option<Field> {
        for loan in object.tied() {
            if let Root::Slot(slot) = loan.root {
                if self.state.slot(slot).taken.is_some() {
                    self.state.slot_mut(slot).taken = None;
                }
            }
        }
        if let Some(root) = self.exact_root(object) {
            let field = (root, offset);
            let whole = !self.state.split.remove(&field);
            self.state.empty.insert(field);
            return whole.then_some(field);
        }
        for loan in object.loans.iter().filter(|l| l.reach == Reach::Inside) {
            self.note_split(loan.root, loan.field.unwrap_or(ANY_FIELD));
        }
        None
    }

    fn note_split(&mut self, root: Root, field: usize) {
        self.state.split.insert((root, field));
        if let Root::Param(param) = root {
            self.summary.params[param].splits.insert(field);
        }
    }

    /// The slot frees its value. If that was the whole chain of some field, the
    /// pointers in the old owner end too.
    pub(super) fn taken_gone(&mut self, slot: usize, cause: Cause, span: Span) {
        let val = self.state.slot(slot);
        if val.is_owned() {
            self.origin_gone(val.taken, cause, span);
        }
    }

    /// The value that was taken out of `origin` is freed.
    fn origin_gone(&mut self, origin: Option<Field>, cause: Cause, span: Span) {
        match origin {
            Some((Root::Param(index), ANY_FIELD)) => self.summary.params[index].ends = true,
            // The mark is stale if the field has got another value by now.
            Some(field) if self.state.empty.contains(&field) => {
                self.chain_gone(field, &BTreeSet::new(), cause, span);
            }
            _ => {}
        }
    }

    /// What a call does to the fields of its arguments.
    pub(super) fn call_fields(&mut self, summary: &Summary, args: &Args, span: Span) {
        for (effect, val) in summary.params.iter().zip(&args.vals) {
            if effect.ends && val.is_owned() {
                self.origin_gone(val.taken, Cause::Changed, span);
            }
        }
        let changes = |s: &Summary| s.params.iter().any(|p| !p.releases.is_empty() || !p.releases_via.is_empty());
        if changes(summary) {
            self.state.empty.clear();
        }
        for (param, (effect, val)) in summary.params.iter().zip(&args.vals).enumerate() {
            for (field, fresh) in &effect.drops {
                match self.exact_root(val) {
                    Some(root) => self.chain_gone((root, *field), fresh, Cause::Changed, span),
                    None => self.some_chain_gone(val, (args.sources[param], *field), fresh, span),
                }
            }
            for object in val.tied() {
                for field in &effect.splits {
                    let led_by = object.part(Some(*field), ANY).field.unwrap_or(ANY_FIELD);
                    self.note_split(object.root, led_by);
                }
            }
        }
    }

    /// The root is another object from here on.
    pub(super) fn forget_fields(&mut self, root: Root) {
        self.state.empty.retain(|(other, _)| *other != root);
        self.state.split.retain(|(other, _)| *other != root);
    }

    /// Fields that are null if the condition has the value `outcome`.
    pub(super) fn null_fields(&self, cond: &TExpr, outcome: bool) -> BTreeSet<Field> {
        let mut out = BTreeSet::new();
        let mut calls = false;
        each_expr(cond, &mut |e| {
            calls |= matches!(e.kind, TExprKind::Call { .. } | TExprKind::CallIndirect { .. });
        });
        if !calls {
            self.collect_null_fields(cond, outcome, &mut out);
        }
        out
    }

    fn collect_null_fields(&self, cond: &TExpr, outcome: bool, out: &mut BTreeSet<Field>) {
        let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind else { return };
        match (op, outcome) {
            (BinOp::And, true) | (BinOp::Or, false) => {
                self.collect_null_fields(lhs, outcome, out);
                self.collect_null_fields(rhs, outcome, out);
            }
            (BinOp::Eq, true) | (BinOp::Neq, false) => {
                let is_null = |e: &TExpr| matches!(e.kind, TExprKind::NullLit);
                let place = if is_null(rhs) { lhs } else { rhs };
                if is_null(lhs) || is_null(rhs) {
                    out.extend(self.owned_place(place));
                }
            }
            _ => {}
        }
    }

    /// `a.b` for an object that is known exactly.
    pub(super) fn owned_place(&self, expr: &TExpr) -> Option<Field> {
        let TExprKind::FieldLoad { base, offset, .. } = &expr.kind else { return None };
        let TExprKind::LoadLocal(slot) = base.kind else { return None };
        if !self.ctx.types.owns_field(&base.ty, *offset) {
            return None;
        }
        let known = self.state.slot(slot);
        let root = if known.is_owned() { Some(Root::Slot(slot)) } else { self.exact_root(&known) };
        root.map(|root| (root, *offset))
    }
}
