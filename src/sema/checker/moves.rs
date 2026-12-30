//! `move x`, `move a.b` and `move a[i]`: a value leaves its owner.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::*;
use crate::syntax::ast::{Expr, ExprKind, Type};

use super::FnChecker;

impl FnChecker<'_> {
    pub(super) fn check_move(&mut self, inner: &Expr, span: Span) -> Result<TExpr, CompileError> {
        let mut place = self.check_expr(inner)?;
        if self.in_contract {
            return Err(self
                .err("E0321", span, "'move' cannot be used in a contract")
                .with_hint("a contract only reads its values: remove 'move'"));
        }
        if let TExprKind::FieldLoad { base, .. } = &mut place.kind {
            self.reach_in_place(base)?;
        }
        let is_place = match &place.kind {
            TExprKind::LoadLocal(slot) => {
                return Ok(TExpr { kind: TExprKind::Move { slot: *slot }, ty: place.ty, span });
            }
            // `own v: T` is a plain number if `T` is.
            TExprKind::FieldLoad { base, offset, .. } => {
                let takes_nothing = place.ty.is_numeric() || place.ty == Type::Bool || self.has_no_empty_value(&place.ty);
                if self.is_plain_field(&base.ty, *offset) {
                    !takes_nothing && !self.holds_no_empty_value(&place.ty)
                } else {
                    self.is_owned_field(&base.ty, *offset) && !takes_nothing
                }
            }
            TExprKind::IndexLoad { base, .. } => base.ty.owned_elements(self.struct_layouts).is_some(),
            _ => false,
        };
        if is_place {
            if let TExprKind::FieldLoad { base, offset, .. } = &place.kind {
                self.keep_sealed(&base.ty, *offset, span)?;
            }
            return Ok(TExpr::take_place(place, span));
        }
        // In a generic function the same place may own its value for another type.
        let is_read = matches!(place.kind, TExprKind::IndexLoad { .. } | TExprKind::FieldLoad { .. });
        if is_read && self.generics.is_instance(self.module.id, &self.function) {
            return Ok(place);
        }
        Err(self
            .err("E0321", inner.span, "'move' takes a local variable, an owned field, or an element of a slice like 'str[]' or 'T[][]'")
            .with_hint(self.how_to_take(inner, &place)))
    }

    /// A move leaves zero, which is not a variant of `enum Level { Low = 1 }`.
    fn has_no_empty_value(&self, ty: &Type) -> bool {
        let Type::Enum(key, _) = ty else { return false };
        !self.struct_layouts.contains_key(key)
            && self.find_enum_def_by_key(key).is_some_and(|def| def.variants.iter().all(|(_, value)| *value != 0))
    }

    /// The same for a plain struct with such an enum somewhere inside. It is copied instead.
    fn holds_no_empty_value(&self, ty: &Type) -> bool {
        let Type::Struct(Some(module), name) = ty else { return self.has_no_empty_value(ty) };
        let layout = self.struct_layouts.get(&format!("{module}::{name}"));
        layout.is_some_and(|l| l.fields.iter().any(|(_, ty, _)| self.holds_no_empty_value(ty)))
    }

    fn how_to_take(&self, inner: &Expr, value: &TExpr) -> &'static str {
        let container = match (&inner.kind, &value.kind) {
            (ExprKind::Index { .. }, TExprKind::Call { args, .. }) if self.has_one_owner(&value.ty) => args.first(),
            _ => None,
        };
        match container {
            Some(map) if self.map_layout(&map.ty).is_some() => "`m.take(key)` takes a value out of a Map",
            Some(_) => "`v.remove(i)` or `v.swap_remove(i)` takes an element out of a Vec, `v.swap(i, j)` swaps two of them",
            None => "remove `move`: this value is copied, or refers to something that has another owner",
        }
    }
}
