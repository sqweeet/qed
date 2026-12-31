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
use crate::syntax::ast::{BinOp, Type};

use super::super::release::Release;
use super::super::state::{add_drop, Ending, Except, Fate, Field};
use super::super::summary::Summary;
use super::super::types::{TyId, ANY};
use super::super::value::{Cause, Dead, Held, Loan, Reach, Root, Val, BEYOND};
use super::super::walk::each_expr;
use super::chains::Given;
use super::mapping::Args;
use super::{Analyzer, Context};

/// Stands for every field of the root.
pub(super) const ANY_FIELD: usize = usize::MAX;

/// Added to the offset of a plain field that is not in the object which owns the
/// chain, but in its nodes.
pub(super) const IN_NODE: usize = 1 << 40;

/// `Val::taken` of an argument that the function owns. Only the caller knows
/// which field held it.
pub(super) fn whole_param(index: usize) -> Field {
    (Root::Param(index), ANY_FIELD)
}

/// What is freed of a chain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Lost {
    Whole,
    /// The nodes behind one of them. Those in front stay, and so do their
    /// plain pointers.
    Rest,
}

/// Nodes that `field` of the root's object owned are freed.
struct ChainGone<'f> {
    root: Root,
    field: usize,
    nodes: Vec<TyId>,
    /// Plain fields that got a new value since, or were reset on every path
    /// that freed the chain.
    fresh: &'f BTreeSet<usize>,
    lost: Lost,
    ctx: &'f Context<'f>,
}

impl Ending for ChainGone<'_> {
    /// `Released` ends borrows that are not stored anywhere.
    fn loan(&self, _: &Loan) -> Fate {
        Fate::Keep
    }

    fn entry(&self, place: Root, held: &Held) -> Fate {
        let in_node = held.within.is_some() || held.offset.is_some_and(|at| at == self.field || at == BEYOND);
        // What `prev` leads to is in front of its own node.
        let is_back = held.at.is_some_and(|spot| {
            self.fresh.contains(&(spot.offset | IN_NODE)) || self.ctx.back.contains(&spot, self.ctx.types)
        });
        let is_kept = in_node && self.lost == Lost::Whole || is_back && self.lost == Lost::Rest;
        let concerned = held.is_own() && place == self.root && !is_kept;
        let Some(loan) = held.loan.filter(|_| concerned) else { return Fate::Keep };
        let inside = matches!(loan.reach, Reach::Inside | Reach::Cells) && loan.field == Some(self.field);
        // Pointers inside the chain are freed with it, and an object behind a
        // plain pointer is most likely one of its nodes.
        let stays = in_node || !held.offset.is_some_and(|at| self.fresh.contains(&at));
        if inside && stays && self.nodes.contains(&loan.ty) { Fate::End } else { Fate::Keep }
    }
}

impl Analyzer<'_> {
    /// The field gets a new value. Returns false if it was empty, so that
    /// nothing is released.
    pub(super) fn overwrite(&mut self, object: &Val, (source, offset): (&TExpr, usize), given: &Given, span: Span) -> bool {
        let with_null = given.val.is_nothing();
        let Some(root) = self.exact_root(object) else {
            if !self.is_known_null(source, offset)
                && !self.from_link((source, offset), given)
                && !self.comes_home(object, &source.ty, offset, given.val)
            {
                self.some_chain_gone(object, (source, offset, given.value), (Lost::Whole, &BTreeSet::new()), span);
            }
            self.state.empty.clear();
            return true;
        };
        let field = (root, offset);
        let was_empty = self.state.empty.contains(&field) || self.is_known_null(source, offset);
        if !was_empty && !self.is_rest(field, given.val) {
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
        if self.is_split(root, field) {
            return;
        }
        if self.nodes_gone((root, field), Lost::Whole, fresh, Except::default(), span) {
            self.lose_chain((root, field), fresh, cause, span);
        }
    }

    /// The same if a callee freed the whole chain or the rest behind a node.
    pub(super) fn chain_lost(&mut self, (root, field): Field, lost: Lost, fresh: &BTreeSet<usize>, span: Span) {
        if !self.is_split(root, field) && self.nodes_gone((root, field), lost, fresh, Except::default(), span) {
            self.lose_chain((root, field), fresh, Cause::Changed, span);
        }
    }

    /// Some nodes of the chain live on somewhere else.
    pub(super) fn is_split(&self, root: Root, field: usize) -> bool {
        let is_here = |from: &Loan| from.root == root && from.reach.is_tied() && from.field.is_none_or(|at| at == field);
        [field, ANY_FIELD].iter().any(|f| self.state.split.contains(&(root, *f))) || self.has_piece(is_here)
    }

    /// Plain fields of a parameter that have a new value on every path.
    pub(super) fn replaced_in(&self, param: usize) -> impl Iterator<Item = usize> + '_ {
        self.state.replaced.iter().filter(move |f| f.param == param && f.part.is_none()).map(|f| f.offset)
    }

    /// Ends plain pointers to the nodes of this chain. False if it has none.
    pub(super) fn nodes_gone(&mut self, (root, field): Field, lost: Lost, fresh: &BTreeSet<usize>, spare: Except, span: Span) -> bool {
        let nodes = self.trusted_nodes(&Loan::new(root, Reach::Inside, ANY, Some(field)));
        if nodes.is_empty() {
            return false;
        }
        self.forget_alone(None);
        if let Root::Param(param) = root {
            let known = self.replaced_in(param).chain(fresh.iter().copied()).collect();
            let gone = if lost == Lost::Whole { &mut self.state.dropped } else { &mut self.state.cut };
            add_drop(gone, (param, field), &known);
            let release = Release { param, via: false, field: Some(field), chain: true };
            self.keep_fields(release, fresh);
            let doubt = self.doubt_of(release);
            self.doubt_nodes(root, &nodes, doubt, spare, span);
        }
        let dead = Rc::new(Dead { owner: self.root_name(root), cause: Cause::Changed, span });
        self.end_loans(&ChainGone { root, field, nodes, fresh, lost, ctx: self.ctx }, &dead, spare);
        true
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
        None
    }

    pub(super) fn note_split(&mut self, root: Root, field: usize) {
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
            self.owner_lost(slot, span);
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
    pub(super) fn call_fields(&mut self, summary: &Summary, args: &Args, call: &TExpr) {
        let span = call.span;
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
            let drops = effect.drops.iter().map(|drop| (Lost::Whole, drop));
            for (lost, (field, fresh)) in drops.chain(effect.cuts.iter().map(|cut| (Lost::Rest, cut))) {
                match self.exact_root(val) {
                    Some(root) => self.chain_lost((root, *field), lost, fresh, span),
                    None => self.some_chain_gone(val, (args.sources[param], *field, call), (lost, fresh), span),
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
        if let Root::Slot(slot) = root {
            self.state.ownerless.forget(slot);
        }
        self.state.each_pieces(|pieces| pieces.retain(|from, _| from.root != root));
    }

    /// Fields that are null if the condition has the value `outcome`.
    pub(super) fn null_fields(&self, cond: &TExpr, outcome: bool) -> Vec<Field> {
        self.null_places(cond, outcome, &|place| self.owned_place(place))
    }

    /// Pointer variables that are null then.
    pub(super) fn null_slots(&self, cond: &TExpr, outcome: bool) -> Vec<usize> {
        self.null_places(cond, outcome, &|place| match place.kind {
            TExprKind::LoadLocal(slot) => {
                let val = self.state.slot(slot);
                let is_known = val.gone.is_none() && val.dead.is_none() && !self.hidden.contains_key(&slot);
                (is_known && matches!(place.ty, Type::Pointer(_))).then_some(slot)
            }
            _ => None,
        })
    }

    pub(super) fn null_places<T>(&self, cond: &TExpr, outcome: bool, place: &dyn Fn(&TExpr) -> Option<T>) -> Vec<T> {
        let mut out = Vec::new();
        let mut calls = false;
        each_expr(cond, &mut |e| {
            calls |= matches!(e.kind, TExprKind::Call { .. } | TExprKind::CallIndirect { .. });
        });
        if !calls {
            collect_nulls(cond, outcome, place, &mut out);
        }
        out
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

/// The places that `cond` compares with null and that are null if it has the
/// value `outcome`.
fn collect_nulls<T>(cond: &TExpr, outcome: bool, find: &dyn Fn(&TExpr) -> Option<T>, out: &mut Vec<T>) {
    let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind else { return };
    match (op, outcome) {
        (BinOp::And, true) | (BinOp::Or, false) => {
            collect_nulls(lhs, outcome, find, out);
            collect_nulls(rhs, outcome, find, out);
        }
        (BinOp::Eq, true) | (BinOp::Neq, false) => {
            let is_null = |e: &TExpr| matches!(e.kind, TExprKind::NullLit);
            let place = if is_null(rhs) { lhs } else { rhs };
            if is_null(lhs) || is_null(rhs) {
                out.extend(find(place));
            }
        }
        _ => {}
    }
}
