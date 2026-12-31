//! Plain pointers into a chain of nodes when its owner loses all of it, or the
//! rest of it behind some node. The nodes of a chain trust each other, see
//! `Types::trusted_nodes`, so the release itself does not tell.
//!
//! What a function does behind the plain pointers of its parameters only its
//! caller can judge: `ParamEffect::drops_via` and `Release::chain`.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::super::release::Release;
use super::super::state::{add_drop, Ending, Except, Fate, Field, Path};
use super::super::summary::Summary;
use super::super::types::{TyId, Types, ANY};
use super::super::value::{Cause, Dead, Held, Loan, Reach, Root, Val};
use super::super::walk::{direct_field, direct_local};
use super::super::writes::place;
use super::mapping::Args;
use super::pieces::is_changed;
use super::Analyzer;

/// Ends pointers into a lost chain that came out of a plain field of a parameter, or from
/// another parameter. Only the caller knows where they lead.
struct ChainDoubted<'f> {
    owner: Root,
    nodes: &'f [TyId],
    doubt: u16,
    table: &'f Types<'f>,
}

impl Ending for ChainDoubted<'_> {
    fn loan(&self, loan: &Loan) -> Fate {
        let is_outside = !loan.reach.is_tied() || loan.root != self.owner;
        let is_asked = is_outside && matches!(loan.root, Root::Param(_));
        let concerned = is_asked && self.table.pointers_in(loan.ty).iter().any(|ty| self.nodes.contains(ty));
        if concerned { Fate::Doubt(self.doubt) } else { Fate::Keep }
    }

    fn entry(&self, _: Root, held: &Held) -> Fate {
        held.loan.map_or(Fate::Keep, |loan| self.loan(&loan))
    }
}

/// The new value of a field: what the program says, and what is known of it.
pub(super) struct Given<'e> {
    pub value: &'e TExpr,
    pub val: &'e Val,
}

/// A chain that a callee freed behind a plain pointer, or its rest.
pub(super) struct ChainEnd {
    at: Loan,
    nodes: Vec<TyId>,
    fresh: BTreeSet<usize>,
    /// The parameter whose fields `fresh` names, if a node lost its rest.
    node_of: Option<usize>,
}

impl Analyzer<'_> {
    /// Borrows that may lead into the chain of a parameter's object are doubted.
    pub(super) fn doubt_nodes(&mut self, owner: Root, nodes: &[TyId], doubt: u16, spare: Except, span: Span) {
        self.state.released.insert(doubt);
        let dead = Rc::new(Dead { owner: self.root_name(owner), cause: Cause::Changed, span });
        self.end_loans(&ChainDoubted { owner, nodes, doubt, table: self.ctx.types }, &dead, spare);
    }

    /// The same as `chain_gone` for one of the objects that `object` may point
    /// to. `by` ran after `object` was read.
    pub(super) fn some_chain_gone(&mut self, object: &Val, (source, field, by): (&TExpr, usize, &TExpr), fresh: &BTreeSet<usize>, span: Span) {
        let types = self.ctx.types;
        let nodes = types.trusted_nodes(&source.ty, Some(field));
        if nodes.is_empty() {
            return;
        }
        if types.is_link(types.id(&source.ty)) {
            return self.rest_gone(object, (source, by), &nodes, span);
        }
        let only = self.same_object(source, object).is_some();
        for loan in &object.loans {
            if loan.reach == Reach::Whole {
                self.chain_gone((loan.root, field), fresh, Cause::Changed, span);
            } else if !loan.reach.is_tied() {
                self.chain_gone_via(loan, (&nodes, only), fresh, span);
                self.chain_gone_behind(loan, source, &nodes, fresh, span);
            }
        }
    }

    /// The node `object` lost the nodes behind it. Which ones of the chain these
    /// are is not known, only that the node itself is not one of them.
    fn rest_gone(&mut self, object: &Val, (source, by): (&TExpr, &TExpr), nodes: &[TyId], span: Span) {
        let kept = self.keep_place(object, source).filter(|_| !is_changed(self, by, source));
        let spare = Except { slot: direct_local(source), id: object.id };
        for loan in &object.loans {
            match (loan.reach, loan.root) {
                (Reach::Inside | Reach::Cells, root) => {
                    let Some(field) = loan.field.filter(|at| !self.is_split(root, *at)) else { continue };
                    let fresh = kept.filter(|(place, _)| *place == root).map(|(_, at)| at).into_iter().collect();
                    self.nodes_gone((root, field), &fresh, spare, span);
                }
                (Reach::Via | Reach::Beyond, Root::Param(_)) if !self.is_split_via(loan, nodes) => {
                    let fresh = kept.filter(|(place, _)| *place == loan.root).map(|(_, at)| at).into_iter().collect();
                    self.rest_gone_via(loan, nodes, &fresh, spare, span);
                }
                (Reach::Via | Reach::Beyond, _) => self.chain_gone_behind(loan, source, nodes, &BTreeSet::new(), span),
                _ => {}
            }
        }
    }

    pub(super) fn is_split_via(&self, at: &Loan, nodes: &[TyId]) -> bool {
        nodes.iter().any(|ty| {
            self.state.unlinked.contains(ty)
                || self.has_piece(|from| !from.reach.is_tied() && (from.root, from.ty) == (at.root, *ty))
        })
    }

    /// The node behind a plain field of a parameter lost those behind it.
    pub(super) fn rest_gone_via(&mut self, at: &Loan, nodes: &[TyId], fresh: &BTreeSet<usize>, spare: Except, span: Span) {
        let Root::Param(param) = at.root else { return };
        let known = self.replaced_in(param).chain(fresh.iter().copied()).collect();
        add_drop(&mut self.state.cut_via, (param, at.field), &known);
        let release = Release { param, via: true, field: at.field, chain: true };
        self.keep_fields(release, fresh);
        let doubt = self.doubt_of(release);
        self.doubt_nodes(at.root, nodes, doubt, spare, span);
    }

    /// A node that `a.b` led to stays where it is, so `a.b` is still right. For
    /// a parameter this is noted as if the field got the same value again.
    fn keep_place(&mut self, object: &Val, source: &TExpr) -> Option<Field> {
        let (slot, offset) = direct_field(source)?;
        let known = self.state.slot(slot);
        let root = if known.is_owned() { Root::Slot(slot) } else { self.exact_root(&known)? };
        let is_plain = !self.type_of(root).is_some_and(|ty| self.ctx.types.owns_field(ty, offset));
        if !is_plain {
            return None;
        }
        if matches!(root, Root::Param(_)) {
            self.replace_field(root, offset);
            let ty = self.ctx.types.id(&source.ty);
            for loan in &object.loans {
                self.hold_at(&Loan::new(root, Reach::Whole, ANY, None), 0, Held::new(Some(offset), ty, *loan));
            }
        }
        Some((root, offset))
    }

    /// The new value of `object.offset` came out of a field of its next node, as
    /// in `before.next = move gone.next`: only `gone` leaves the chain.
    pub(super) fn from_link(&self, (object, offset): (&TExpr, usize), given: &Given) -> bool {
        let is_link = |ty: &Type| self.ctx.types.is_link(self.ctx.types.id(ty));
        let next = path_of(object).map(|(slot, mut fields)| {
            fields.push(place(&object.ty, offset));
            (slot, fields)
        });
        let is_next = |base: &TExpr| direct_local(base).is_some() || next.is_some() && path_of(base) == next;
        let place = given.value.taken_place().is_some_and(|place| match &place.kind {
            TExprKind::FieldLoad { base, offset, .. } => {
                is_link(&base.ty) && is_next(base) && (is_link(&object.ty) || self.is_front(base, *offset))
            }
            _ => false,
        });
        place || given.val.taken.and_then(|(root, _)| self.type_of(root)).is_some_and(is_link)
    }

    pub(super) fn is_known_null(&self, object: &TExpr, offset: usize) -> bool {
        path_of(object).is_some_and(|(slot, mut fields)| {
            fields.push(place(&object.ty, offset));
            self.state.nulls.contains(&(slot, fields))
        })
    }

    /// `object.offset` is null from now on.
    pub(super) fn learn_null(&mut self, object: &TExpr, offset: usize) {
        if let Some((slot, mut fields)) = path_of(object).filter(|(slot, _)| !self.hidden.contains_key(slot)) {
            fields.push(place(&object.ty, offset));
            self.state.nulls.insert((slot, fields));
        }
    }

    /// A field of some object of this type gets a new value.
    pub(super) fn forget_null(&mut self, object: &Type, offset: usize, ty: &Type) {
        let changed = place(object, offset);
        let whole = matches!(ty, Type::Struct(..));
        self.state.nulls.retain(|(_, fields)| !whole && !fields.contains(&changed));
        self.state.names.retain(|(_, (_, fields))| !whole && !fields.contains(&changed));
    }

    /// The same for everything that the call may write.
    pub(super) fn forget_nulls(&mut self, call: &TExpr) {
        self.forget_stores(call);
        let writes = self.ctx.writes;
        let is_written = |fields: &[(Type, usize)]| fields.iter().any(|(ty, at)| writes.in_itself(call, ty, *at));
        self.state.nulls.retain(|(_, fields)| !is_written(fields));
        self.state.names.retain(|(_, (_, fields))| !is_written(fields));
    }

    /// Paths that are null if the condition has the value `outcome`.
    pub(super) fn nulls_if(&self, cond: &TExpr, outcome: bool) -> Vec<Path> {
        self.null_places(cond, outcome, &|place| {
            path_of(place).filter(|(slot, fields)| !fields.is_empty() && !self.hidden.contains_key(slot))
        })
    }

    /// The owner of the chain is behind a plain pointer of a parameter. `only`:
    /// no other object was there before.
    fn chain_gone_via(&mut self, at: &Loan, (nodes, only): (&[TyId], bool), fresh: &BTreeSet<usize>, span: Span) {
        let Root::Param(param) = at.root else { return };
        let reset = self.state.reset_via.iter().filter(|(index, field, _)| only && (*index, *field) == (param, at.field));
        let known = reset.map(|(.., offset)| *offset).chain(fresh.iter().copied()).collect();
        add_drop(&mut self.state.dropped_via, (param, at.field, only), &known);
        let doubt = self.doubt_of(Release { param, via: true, field: at.field, chain: true });
        self.doubt_nodes(at.root, nodes, doubt, Except::default(), span);
    }

    /// The plain field at `offset` of an object gets a new value.
    pub(super) fn reset_behind(&mut self, source: &TExpr, object: &Val, offset: usize) {
        let Some(Loan { root: Root::Param(param), field, .. }) = self.same_object(source, object) else { return };
        self.state.reset_via.insert((param, field, offset));
        if let Some(fresh) = self.state.dropped_via.get_mut(&(param, field, true)) {
            fresh.insert(offset);
        }
    }

    /// The chains that a callee freed behind plain pointers in its arguments,
    /// as the caller sees them before the call.
    pub(super) fn chains_behind(&self, summary: &Summary, args: &Args) -> Vec<ChainEnd> {
        let mut out = Vec::new();
        let mut add = |param: usize, field: Option<usize>, fresh: &BTreeSet<usize>, node_of: Option<usize>| {
            let release = Release { param, via: true, field, chain: true };
            for (at, mut nodes) in self.released_places(&release, &summary.released_types(&release), args) {
                nodes.retain(|ty| self.ctx.types.is_link(*ty));
                out.push(ChainEnd { at, nodes, fresh: fresh.clone(), node_of });
            }
        };
        for (param, effect) in summary.params.iter().enumerate().take(args.vals.len()) {
            effect.drops_via.iter().for_each(|(field, fresh)| add(param, *field, fresh, None));
            effect.cuts_via.iter().for_each(|(field, fresh)| add(param, *field, fresh, Some(param)));
        }
        out
    }

    pub(super) fn end_chains_behind(&mut self, chains: Vec<ChainEnd>, args: &Args, span: Span) {
        for ChainEnd { at, nodes, fresh, node_of } in chains {
            if let Some(param) = node_of {
                // The fields are those of the argument itself.
                let root = self.exact_root(&args.vals[param]);
                let fresh = if root == Some(at.root) { fresh } else { BTreeSet::new() };
                match at.field.filter(|_| at.reach.is_tied()) {
                    Some(field) if self.is_split(at.root, field) => {}
                    Some(field) => {
                        self.nodes_gone((at.root, field), &fresh, Except::default(), span);
                    }
                    None => self.rest_gone_via(&at, &nodes, &fresh, Except::default(), span),
                }
                continue;
            }
            match at.field {
                Some(field) if at.reach.is_tied() => self.chain_gone((at.root, field), &fresh, Cause::Changed, span),
                _ => self.chain_gone_via(&at, (&nodes, false), &fresh, span),
            }
        }
    }
}

/// `a.b.c` without calls and indexes.
pub(super) fn path_of(expr: &TExpr) -> Option<Path> {
    match &expr.kind {
        TExprKind::LoadLocal(slot) => Some((*slot, Vec::new())),
        TExprKind::Cast { expr, .. } => path_of(expr),
        TExprKind::FieldLoad { base, offset, .. } => {
            let (slot, mut fields) = path_of(base)?;
            fields.push(place(&base.ty, *offset));
            Some((slot, fields))
        }
        _ => None,
    }
}
