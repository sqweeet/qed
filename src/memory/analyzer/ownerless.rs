//! Lost chains behind the plain fields of a local, see `state::Ownerless`.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::diagnostics::Span;
use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::super::ownerless::Place;
use super::super::types::TyId;
use super::super::value::{Cause, Dead, Loan, Reach, Root, Val};
use super::super::writes::place;
use super::super::walk::path_of;
use super::Analyzer;

impl Analyzer<'_> {
    /// The plain field at `offset` of the only object that `object` leads to.
    fn place_behind(&self, object: &Val, ty: &Type, offset: usize) -> Option<Place> {
        let loan = object.single_loan()?;
        self.place_of(&Loan { ty: self.ctx.types.id(ty), ..loan }, offset)
    }

    pub(super) fn place_of(&self, object: &Loan, offset: usize) -> Option<Place> {
        let Root::Slot(slot) = object.root else { return None };
        let via = match object.reach {
            Reach::Whole => None,
            Reach::Via => Some(object.field?),
            _ => return None,
        };
        Some((slot, via, object.ty, offset))
    }

    /// `object.offset = val` for a plain field.
    pub(super) fn store_behind(&mut self, object: &Val, ty: &Type, offset: usize, val: &Val) {
        let Some(place) = self.place_behind(object, ty, offset) else {
            let ty = self.ctx.types.id(ty);
            return self.state.ownerless.forget_fresh(|at, field| (at, field) == (ty, offset));
        };
        let sources = val.loans.iter().filter(|l| !l.reach.is_tied()).filter_map(|l| match (l.root, l.field) {
            (Root::Slot(slot), Some(field)) => Some((slot, field)),
            _ => None,
        });
        self.state.ownerless.store(place, sources.collect());
    }

    /// The same, done by a callee.
    pub(super) fn refresh_behind(&mut self, object: &Val, ty: &Type, offset: usize) {
        if let Some(place) = self.place_behind(object, ty, offset) {
            self.state.ownerless.refresh(&place);
        }
    }

    pub(super) fn forget_stores(&mut self, call: &TExpr) {
        let (types, writes) = (self.ctx.types, self.ctx.writes);
        self.state.ownerless.forget_fresh(|ty, offset| writes.in_itself(call, &types.name(ty), offset));
    }

    /// The chain with the object `source` lost nodes, or all of them. `source`
    /// is behind a plain field of a local, and so is what holds the chain.
    pub(super) fn chain_gone_behind(&mut self, at: &Loan, source: &TExpr, nodes: &[TyId], fresh: &BTreeSet<usize>, span: Span) {
        if let Some((_, path)) = path_of(source).filter(|_| !self.is_split_via(at, nodes)) {
            self.nodes_gone_behind(at, path.last(), nodes, fresh, span);
        }
    }

    /// The same for nodes that were taken out before. `at_node` is the field that
    /// leads to the node in front of them.
    pub(super) fn nodes_gone_behind(&mut self, at: &Loan, at_node: Option<&(Type, usize)>, nodes: &[TyId], fresh: &BTreeSet<usize>, span: Span) {
        let types = self.ctx.types;
        let (Root::Slot(slot), Some(field)) = (at.root, at.field) else { return };
        let holder = self.type_of(at.root).and_then(|ty| types.pointee(ty)).and_then(|layout| {
            layout.fields.iter().find(|(_, _, offset)| *offset == field).map(|(_, ty, _)| ty)
        });
        let Some(holder) = holder.filter(|ty| !types.is_link(types.id(ty))) else { return };
        let id = types.id(holder);
        // `b.list.tail.next = null`: the node at `b.list.tail` stays.
        let kept = at_node.filter(|(ty, at)| *ty == place(holder, *at).0).map(|(_, at)| (slot, Some(field), id, *at));
        let fields = types.pointee(holder).into_iter().flat_map(|layout| &layout.fields);
        let inside = fields.filter(|(_, ty, offset)| {
            nodes.contains(&types.id(ty)) && !types.owns_field(holder, *offset) && !fresh.contains(offset)
        });
        let dead = Rc::new(Dead { owner: self.root_name(at.root), cause: Cause::Changed, span });
        self.state.ownerless.lose((slot, field), inside.map(|(.., offset)| (slot, Some(field), id, *offset)), kept, &dead);
    }
}
