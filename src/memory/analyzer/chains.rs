//! Plain pointers into a chain of nodes when its owner loses all of it, or the
//! rest of it behind some node. The nodes of a chain trust each other, see
//! `Types::trusted_nodes`, so the release itself does not tell.
//!
//! What a function does behind the plain pointers of its parameters only its
//! caller can judge: `ParamEffect::drops_via` and `Release::chain`.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::diagnostics::Span;
use crate::sema::ir::TExpr;

use super::super::release::Release;
use super::super::state::{add_drop, Ending, Except, Fate};
use super::super::summary::Summary;
use super::super::types::{TyId, Types};
use super::super::value::{Cause, Dead, Held, Loan, Reach, Root, Val};
use super::mapping::Args;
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

impl Analyzer<'_> {
    /// Borrows that may lead into the chain of a parameter's object are doubted.
    pub(super) fn doubt_nodes(&mut self, owner: Root, nodes: &[TyId], doubt: u16, span: Span) {
        self.state.released.insert(doubt);
        let dead = Rc::new(Dead { owner: self.root_name(owner), cause: Cause::Changed, span });
        self.end_loans(&ChainDoubted { owner, nodes, doubt, table: self.ctx.types }, &dead, Except::default());
    }

    /// The same as `chain_gone` for one of the objects that `object` may point
    /// to. It owns nodes, but is none: which nodes of a chain lost the ones
    /// behind them is not known.
    pub(super) fn some_chain_gone(&mut self, object: &Val, (source, field): (&TExpr, usize), fresh: &BTreeSet<usize>, span: Span) {
        let types = self.ctx.types;
        let nodes = types.trusted_nodes(&source.ty, Some(field));
        if nodes.is_empty() || types.is_link(types.id(&source.ty)) {
            return;
        }
        let only = self.same_object(source, object).is_some();
        for loan in &object.loans {
            if loan.reach == Reach::Whole {
                self.chain_gone((loan.root, field), fresh, Cause::Changed, span);
            } else if !loan.reach.is_tied() {
                self.chain_gone_via(loan, (&nodes, only), fresh, span);
            }
        }
    }

    /// The owner of the chain is behind a plain pointer of a parameter. `only`:
    /// no other object was there before.
    fn chain_gone_via(&mut self, at: &Loan, (nodes, only): (&[TyId], bool), fresh: &BTreeSet<usize>, span: Span) {
        let Root::Param(param) = at.root else { return };
        let reset = self.state.reset_via.iter().filter(|(index, field, _)| only && (*index, *field) == (param, at.field));
        let known = reset.map(|(.., offset)| *offset).chain(fresh.iter().copied()).collect();
        add_drop(&mut self.state.dropped_via, (param, at.field, only), &known);
        let doubt = self.doubt_of(Release { param, via: true, field: at.field, chain: true });
        self.doubt_nodes(at.root, nodes, doubt, span);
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
    pub(super) fn chains_behind(&self, summary: &Summary, args: &Args) -> Vec<(Loan, Vec<TyId>, BTreeSet<usize>)> {
        let mut out = Vec::new();
        for (param, effect) in summary.params.iter().enumerate().take(args.vals.len()) {
            for (field, fresh) in &effect.drops_via {
                let release = Release { param, via: true, field: *field, chain: true };
                let released = summary.released_types(&release);
                let places = self.released_places(&release, &released, args);
                out.extend(places.into_iter().map(|(at, nodes)| (at, nodes, fresh.clone())));
            }
        }
        out
    }

    pub(super) fn end_chains_behind(&mut self, chains: Vec<(Loan, Vec<TyId>, BTreeSet<usize>)>, span: Span) {
        for (at, nodes, fresh) in chains {
            match at.field {
                Some(field) if at.reach.is_tied() => self.chain_gone((at.root, field), &fresh, Cause::Changed, span),
                _ => self.chain_gone_via(&at, (&nodes, false), &fresh, span),
            }
        }
    }
}
