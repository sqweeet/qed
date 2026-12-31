//! The first node of a chain. `list.head = move list.head.next` frees only that
//! node, but `list.head = move cursor.next` frees all nodes up to the cursor.
//! After `list.head.next = null` it is the only one, so a store to one of its
//! plain fields replaces what any node of the list had there. The same holds
//! after `list.head.next = new Node { ... }` as long as nobody stores to the new
//! nodes: `State::nulls` has the path of the first node with `ALONE` for that.

use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::super::state::{Field, Path};
use super::super::value::Root;
use super::super::walk::{direct_local, each_expr, path_of};
use super::super::writes::place;
use super::chains::Given;
use super::fields::IN_NODE;
use super::Analyzer;

/// Stands for a field of a node that is null while the nodes behind it are new.
const ALONE: usize = usize::MAX;

fn new_in(slot: usize, value: &TExpr) -> Path {
    (slot, vec![place(&value.ty, ALONE)])
}

impl Analyzer<'_> {
    /// `slot` has the value of `value` now.
    pub(super) fn note_name(&mut self, slot: usize, value: &TExpr) {
        let path = path_of(value).filter(|(root, fields)| *root != slot && !fields.is_empty());
        if let Some(path) = path.filter(|(root, _)| ![slot, *root].iter().any(|s| self.hidden.contains_key(s))) {
            self.state.names.insert((slot, path));
        }
    }

    /// `node` is the first one of its chain, and only the link at `offset` leads
    /// to others.
    pub(super) fn is_front(&self, node: &TExpr, offset: usize) -> bool {
        let Some((slot, fields)) = path_of(node) else { return false };
        let names = self.state.names.iter().filter(|(name, _)| *name == slot && fields.is_empty());
        let is_first = self.is_owner_field(&fields) || names.into_iter().any(|(_, (_, path))| self.is_owner_field(path));
        is_first && self.other_links(&node.ty, offset).into_iter().all(|at| self.is_known_null(node, at))
    }

    /// The plain field at `offset` of `node` gets a new value.
    pub(super) fn refresh_alone(&mut self, node: &TExpr, offset: usize) {
        let Some((root, field)) = self.alone_in(node) else { return };
        let ty = self.ctx.types.id(&node.ty);
        self.drop_held(root, |h| h.offset == Some(field) && h.at.is_some_and(|at| (at.ty, at.offset) == (ty, offset)));
        if let Root::Param(param) = root {
            if let Some(fresh) = self.state.cut.get_mut(&(param, field)) {
                fresh.insert(offset | IN_NODE);
            }
        }
    }

    /// The field that owns `node`, if that is the only node of the chain.
    fn alone_in(&self, node: &TExpr) -> Option<Field> {
        let types = self.ctx.types;
        let (slot, fields) = path_of(node)?;
        let named = self.state.names.iter().filter(|(name, _)| *name == slot && fields.is_empty()).map(|(_, path)| path);
        let (owner, path) = named.chain([&(slot, fields.clone())]).find(|(_, path)| path.len() == 1 && self.is_owner_field(path))?.clone();
        let links = self.links(&node.ty);
        let has_none = links.iter().all(|at| self.is_known_null(node, *at));
        if !types.is_link(types.id(&node.ty)) || !has_none && !self.is_known_null(node, ALONE) {
            return None;
        }
        let known = self.state.slot(owner);
        let root = if known.is_owned() { Root::Slot(owner) } else { self.exact_root(&known)? };
        Some((root, path[0].1))
    }

    fn links(&self, node: &Type) -> Vec<usize> {
        let owned = self.ctx.types.pointee(node).into_iter().flat_map(|layout| &layout.owned_fields);
        owned.filter(|(_, ty)| self.has_nodes(ty)).map(|(at, _)| *at).collect()
    }

    fn has_nodes(&self, ty: &Type) -> bool {
        let types = self.ctx.types;
        types.parts_of(types.id(ty)).iter().any(|part| types.is_link(*part))
    }

    /// `node.offset` gets the value. Has that only new nodes, and `node` no others?
    pub(super) fn will_be_alone(&self, node: &TExpr, offset: usize, given: &Given) -> bool {
        let Given { value, val } = given;
        let is_first = path_of(node).is_some_and(|(_, fields)| self.is_owner_field(&fields));
        let is_new = direct_local(value).map_or_else(|| self.makes_nodes(value), |slot| self.state.nulls.contains(&new_in(slot, value)));
        is_first
            && is_new
            && val.held.is_empty()
            && val.taken.is_none()
            && val.pieces.is_empty()
            && self.links(&node.ty).iter().all(|at| *at == offset || self.is_known_null(node, *at))
    }

    /// No node that was there before is in the value.
    fn makes_nodes(&self, value: &TExpr) -> bool {
        let mut is_new = true;
        each_expr(value, &mut |e| {
            is_new &= !self.has_nodes(&e.ty)
                || e.taken_place().is_none()
                    && matches!(e.kind, TExprKind::NullLit | TExprKind::NewStruct { .. } | TExprKind::Call { .. });
        });
        is_new
    }

    /// The value of an assignment that is computed before the place, see
    /// `settle_value` in `sema/checker/place.rs`.
    pub(super) fn note_new(&mut self, slot: usize, value: &TExpr) {
        if self.slots.names[slot] == "__qed_assign" && self.has_nodes(&value.ty) && self.makes_nodes(value) {
            self.state.nulls.insert(new_in(slot, value));
        }
    }

    pub(super) fn learn_alone(&mut self, node: &TExpr) {
        self.learn_null(node, ALONE);
    }

    /// The new nodes may be others now, or have other pointers. A store to
    /// `except` does not change them.
    pub(super) fn forget_alone(&mut self, except: Option<&TExpr>) {
        let same = except.and_then(path_of).map(|(slot, mut fields)| {
            fields.extend(except.map(|node| place(&node.ty, ALONE)));
            (slot, fields)
        });
        self.state.nulls.retain(|path| path.1.last().is_none_or(|(_, at)| *at != ALONE) || Some(path) == same.as_ref());
    }

    /// The path ends at the field where an object that is no node owns a chain.
    fn is_owner_field(&self, fields: &[(Type, usize)]) -> bool {
        let types = self.ctx.types;
        fields.last().is_some_and(|(ty, at)| {
            let ty = Type::Pointer(Box::new(ty.clone()));
            !types.is_link(types.id(&ty)) && types.owns_field(&ty, *at)
        })
    }

    /// Fields besides `offset` that own nodes too.
    fn other_links(&self, node: &Type, offset: usize) -> Vec<usize> {
        let types = self.ctx.types;
        let owned = types.pointee(node).into_iter().flat_map(|layout| &layout.owned_fields);
        owned.filter(|(at, ty)| *at != offset && types.has_part(types.id(ty), types.id(node))).map(|(at, _)| *at).collect()
    }
}
