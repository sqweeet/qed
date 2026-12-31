//! Nodes that left a chain with `move` and have an owner that the analysis
//! follows. As long as they live, plain pointers into the chain may lead to
//! them, so these stay valid. If the nodes are freed, the pointers end. If they
//! go back, the chain is whole again.
//!
//! A single node without others behind it does not count: which pointers led
//! to it is not known.

use std::collections::BTreeSet;

use crate::diagnostics::Span;
use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::super::release::Release;
use super::super::state::{add_drop, Except};
use super::super::summary::Summary;
use super::super::types::{TyId, ANY};
use super::super::value::{add_pieces, Loan, Piece, Pieces, Reach, Root, Val};
use super::fields::{Lost, ANY_FIELD};
use super::mapping::Args;
use super::Analyzer;

impl Analyzer<'_> {
    /// `move object.offset`: what the value and its owner are pieces of.
    pub(super) fn pieces_of(&self, object: &Val, (source, offset): (&TExpr, usize)) -> Pieces {
        let mut out = Pieces::new();
        let (types, node) = (self.ctx.types, &source.ty);
        for loan in object.tied() {
            if let Root::Slot(slot) = loan.root {
                add_pieces(&mut out, &self.state.slot(slot).pieces);
            }
        }
        let Some(ty) = self.node_type(node, Some(offset)) else { return out };
        if let Some(root) = self.exact_root(object) {
            out.insert(Loan::new(root, Reach::Inside, ANY, Some(offset)), Piece { near: true, ..Piece::default() });
            return out;
        }
        let near = !types.is_link(types.id(node)) || self.is_front(source, offset);
        for loan in &object.loans {
            if let Some(from) = self.chain_at(loan, ty) {
                out.insert(from, Piece { split: true, near, ..Piece::default() });
            }
        }
        out
    }

    /// The nodes of the chain in this field, whether a node or its holder has it.
    fn node_type(&self, holder: &Type, field: Option<usize>) -> Option<TyId> {
        self.ctx.types.trusted_nodes(holder, field).into_iter().min()
    }

    /// Names the chain that the node at `node` belongs to.
    fn chain_at(&self, node: &Loan, ty: TyId) -> Option<Loan> {
        match node.reach {
            Reach::Whole => None,
            Reach::Inside | Reach::Cells => {
                (!self.is_arena(node.root)).then(|| Loan::new(node.root, Reach::Inside, ANY, node.field))
            }
            Reach::Via | Reach::Beyond => {
                (node.root != Root::Holder).then(|| Loan::new(node.root, Reach::Beyond, ty, node.field))
            }
        }
    }

    /// Does some owner have nodes of this chain while others are still there?
    pub(super) fn has_piece(&self, is_chain: impl Fn(&Loan) -> bool) -> bool {
        self.state.owners().any(|val| val.pieces.iter().any(|(from, piece)| piece.split && is_chain(from)))
    }

    /// The value goes back to the chain that it came from.
    pub(super) fn comes_home(&self, object: &Val, node: &Type, offset: usize, given: &Val) -> bool {
        let Some(ty) = self.node_type(node, Some(offset)) else { return false };
        let whole = self.exact_root(object).map(|root| Loan::new(root, Reach::Inside, ANY, Some(offset)));
        let mut chains = object.loans.iter().filter_map(|loan| self.chain_at(loan, ty)).chain(whole);
        let inside = self.ctx.types.is_link(self.ctx.types.id(node));
        chains.any(|chain| given.pieces.get(&chain).is_some_and(|piece| inside || piece.near))
    }

    /// The new value of the field `at` is what was left of its nodes, so only
    /// those that the program took it from are freed.
    pub(super) fn is_rest(&self, (root, offset): (Root, usize), given: &Val) -> bool {
        let is_chain = |from: &Loan| from.root == root && from.reach.is_tied() && from.field == Some(offset);
        let inside = self.type_of(root).is_some_and(|ty| self.ctx.types.is_link(self.ctx.types.id(ty)));
        let is_rest = |piece: &Piece| piece.split && !piece.mixed && (inside || piece.near);
        given.pieces.iter().any(|(from, piece)| is_chain(from) && is_rest(piece))
    }

    /// The object owns the value now.
    pub(super) fn put_pieces(&mut self, object: &Val, node: &Type, offset: Option<usize>, given: &Val) {
        let ty = self.node_type(node, offset).unwrap_or_else(|| self.ctx.types.id(node));
        let whole = self.exact_root(object).map(|root| Loan::new(root, Reach::Inside, ANY, offset));
        let homes: BTreeSet<Loan> = object.loans.iter().filter_map(|loan| self.chain_at(loan, ty)).chain(whole).collect();
        if !given.is_nothing() && !given.pieces.keys().any(|from| homes.contains(from)) {
            self.state.each_pieces(|pieces| {
                pieces.iter_mut().filter(|(from, _)| homes.contains(from)).for_each(|(_, piece)| piece.mixed = true);
            });
        }
        if given.pieces.is_empty() {
            return;
        }
        let mut rest = given.pieces.clone();
        rest.retain(|from, _| !homes.contains(from));
        let owner = object.single_loan().filter(|l| l.reach.is_tied() && !object.raw && !self.is_arena(l.root));
        match owner.map(|l| l.root) {
            Some(Root::Slot(slot)) if self.state.slot(slot).is_owned() => {
                rest.retain(|from, _| from.root != Root::Slot(slot));
                add_pieces(&mut self.state.slot_mut(slot).pieces, &rest);
            }
            _ => self.lose_sight(&rest),
        }
    }

    /// Nobody follows these nodes any more. They may live on, so the pointers
    /// into their chains are trusted from now on.
    pub(super) fn lose_sight(&mut self, pieces: &Pieces) {
        for from in pieces.iter().filter(|(_, piece)| piece.split).map(|(from, _)| from) {
            if from.reach.is_tied() {
                self.note_split(from.root, from.field.unwrap_or(ANY_FIELD));
            } else {
                self.state.unlinked.insert(from.ty);
            }
        }
    }

    /// These nodes are freed.
    pub(super) fn pieces_gone(&mut self, pieces: Pieces, span: Span) {
        for (from, Piece { fresh, .. }) in pieces {
            if !from.reach.is_tied() {
                self.rest_gone_via(&from, &[from.ty], &fresh, Except::default(), span);
                self.nodes_gone_behind(&from, None, &[from.ty], &BTreeSet::new(), span);
                continue;
            }
            for field in self.chain_fields(from.root, from.field) {
                self.nodes_gone((from.root, field), Lost::Rest, &fresh, Except::default(), span);
            }
        }
    }

    /// The fields that own nodes: `known`, or all of them.
    fn chain_fields(&self, root: Root, known: Option<usize>) -> Vec<usize> {
        let Some(ty) = self.type_of(root) else { return Vec::new() };
        let types = self.ctx.types;
        let fields = types.pointee(ty).into_iter().flat_map(|l| &l.owned_fields);
        // A node may own a string too, which leads to no other node.
        let has_nodes = |at: usize, field: &Type| {
            types.trusted_nodes(ty, Some(at)).into_iter().any(|node| types.has_part(types.id(field), node))
        };
        fields
            .filter(|(at, _)| known.is_none_or(|field| field == *at))
            .filter(|(at, field)| has_nodes(*at, field))
            .map(|(at, _)| *at)
            .collect()
    }

    /// Something in the variable is freed. That may be any of its nodes.
    pub(super) fn owner_lost(&mut self, slot: usize, span: Span) {
        let val = self.state.slot(slot);
        if val.is_owned() && !val.pieces.is_empty() {
            self.state.slot_mut(slot).pieces.clear();
            self.pieces_gone(val.pieces.clone(), span);
        }
    }

    /// The field of an object in a variable gets a new value. Its old nodes may
    /// be the ones from the other chain.
    pub(super) fn part_lost(&mut self, object: &Val, node: &Type, offset: usize, span: Span) {
        if self.ctx.types.trusted_nodes(node, Some(offset)).is_empty() {
            return;
        }
        for loan in object.tied() {
            if let Root::Slot(slot) = loan.root {
                self.owner_lost(slot, span);
            }
        }
    }

    /// The same after a callee has released objects of these types there.
    pub(super) fn released_part(&mut self, at: Loan, types: &[TyId], span: Span) {
        if let (Root::Slot(slot), true) = (at.root, types.iter().any(|ty| self.ctx.types.is_link(*ty))) {
            self.owner_lost(slot, span);
        }
    }

    /// Variables whose links are all null hold no piece: at most one node.
    pub(super) fn settle_pieces(&mut self) {
        for slot in 0..self.slots.types.len() {
            if self.state.slot(slot).pieces.is_empty() {
                continue;
            }
            let root = Root::Slot(slot);
            let fields = self.chain_fields(root, None);
            if !fields.is_empty() && fields.iter().all(|at| self.state.empty.contains(&(root, *at))) {
                self.state.slot_mut(slot).pieces.clear();
            }
        }
    }

    /// The object has another value in this field now, or none. For an own
    /// field, nothing that is still in the chain belongs together with a piece.
    pub(super) fn refresh_pieces(&mut self, root: Root, offset: usize) {
        self.state.each_pieces(|pieces| {
            for (from, piece) in pieces.iter_mut().filter(|(from, _)| from.root == root) {
                piece.fresh.insert(offset);
                piece.split &= from.field != Some(offset) || !from.reach.is_tied();
            }
        });
    }

    /// The returned value takes these nodes along.
    pub(super) fn return_pieces(&mut self, val: &Val) {
        for (from, piece) in val.pieces.iter().filter(|(from, _)| matches!(from.root, Root::Param(_))) {
            add_drop(&mut self.summary.gives, *from, &piece.fresh);
        }
    }

    /// The same for the result of a call.
    pub(super) fn given_pieces(&self, summary: &Summary, args: &Args) -> Pieces {
        let mut out = Pieces::new();
        for (from, fresh) in &summary.gives {
            let mut found = Val::none();
            self.map_loan(from, args, None, &mut found);
            let owner = match from.root {
                Root::Param(index) => args.vals.get(index).and_then(|val| self.exact_root(val)),
                _ => None,
            };
            for loan in &found.loans {
                let fresh = if owner == Some(loan.root) { fresh.clone() } else { BTreeSet::new() };
                let ty = if from.ty == ANY { loan.ty } else { from.ty };
                if let Some(chain) = self.chain_at(loan, ty) {
                    let mut one = Pieces::new();
                    one.insert(chain, Piece { fresh, split: true, ..Piece::default() });
                    add_pieces(&mut out, &one);
                }
            }
        }
        out
    }

    /// Consumed arguments with nodes of some chain. The callee frees them or
    /// gives them to somebody.
    pub(super) fn pass_pieces(&mut self, summary: Option<&Summary>, args: &[impl std::ops::Deref<Target = Val>], span: Span) {
        for (index, val) in args.iter().enumerate().filter(|(_, val)| val.is_owned() && !val.pieces.is_empty()) {
            let effect = summary.and_then(|s| s.params.get(index));
            if effect.is_some_and(|effect| effect.ends) {
                self.pieces_gone(val.pieces.clone(), span);
            } else if effect.is_none_or(|effect| effect.consumes || effect.leaks) {
                self.lose_sight(&val.pieces);
            }
        }
    }

    /// The release did not concern these plain fields of the parameter.
    pub(super) fn keep_fields(&mut self, release: Release, fields: &BTreeSet<usize>) {
        let doubt = self.doubt_of(release);
        self.state.kept.retain(|(_, field, number)| *number != doubt || fields.contains(field));
        self.state.kept.extend(fields.iter().map(|field| (release.param, *field, doubt)));
    }
}

/// True if `value` calls something that may change what `place` leads to.
pub(super) fn is_changed(this: &Analyzer, value: &TExpr, place: &TExpr) -> bool {
    use crate::sema::ir::TExprKind;
    match &place.kind {
        TExprKind::FieldLoad { base, offset, .. } => {
            this.ctx.writes.in_expr(value, &base.ty, *offset) || is_changed(this, value, base)
        }
        TExprKind::Cast { expr, .. } => is_changed(this, value, expr),
        _ => false,
    }
}
