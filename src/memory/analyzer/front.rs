//! The first node of a chain. `list.head = move list.head.next` frees only that
//! node, but `list.head = move cursor.next` frees all nodes up to the cursor.

use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::chains::path_of;
use super::Analyzer;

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
