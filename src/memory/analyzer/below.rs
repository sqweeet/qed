//! Finds the variable below whose object a place lies, see `above.rs`.

use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::super::above::Given;
use super::super::walk::direct_local;
use super::Analyzer;

/// The variable that holds this pointer. A struct by value has no such place:
/// a copy of it shares the memory that a release through the original frees.
pub(super) fn pointer_slot(value: &TExpr) -> Option<usize> {
    direct_local(value).filter(|_| matches!(value.ty, Type::Pointer(_)))
}

impl Analyzer<'_> {
    /// `c` for the place `c.left.right`, if every field on the way owns the
    /// next object.
    pub(super) fn owner_slot(&self, place: &TExpr) -> Option<usize> {
        match &place.kind {
            TExprKind::FieldLoad { base, offset, .. } => {
                let owns = matches!(base.ty, Type::Pointer(_)) && self.ctx.types.owns_field(&base.ty, *offset);
                // In an arena, `own` fields only refer to their objects.
                self.owner_slot(base).filter(|slot| owns && !self.is_in_arena(*slot))
            }
            _ => direct_local(place),
        }
    }

    /// What the assignment of this value tells about the variable.
    pub(super) fn given(&self, value: &TExpr) -> Given {
        match (&value.kind, pointer_slot(value)) {
            (TExprKind::NullLit, _) => Given::Null,
            (TExprKind::Cast { expr, .. }, _) if matches!(expr.kind, TExprKind::NullLit) => Given::Null,
            (_, Some(slot)) if self.is_in_arena(slot) => Given::Other,
            (_, Some(slot)) => Given::Copy(slot),
            _ if !matches!(value.ty, Type::Pointer(_)) => Given::Other,
            _ => self.owner_slot(value).map_or(Given::Other, Given::Below),
        }
    }

    fn is_in_arena(&self, slot: usize) -> bool {
        self.state.slot(slot).loans.iter().any(|loan| self.is_arena(loan.root))
    }
}
