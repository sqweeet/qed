//! `free(x)`: what may be freed by hand, and what the variables hold then.

use std::collections::BTreeSet;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::build::cast;
use super::super::value::{Cause, Gone, Owns, Val};
use super::super::walk::direct_local;
use super::fields::Lost;
use super::{Analyzer, Res};

impl Analyzer<'_> {
    pub(super) fn free(&mut self, target: &TExpr, span: Span, out: &mut Vec<TStmt>) -> Result<(), CompileError> {
        if let Some(slot) = direct_local(target) {
            if let Some(gone) = self.state.slot(slot).gone {
                self.lend_at(gone.span);
                return Err(self.free_gone_error(slot, gone, span));
            }
            if self.state.slot(slot).dead.is_some() {
                return Err(self.free_dead_error(slot, span));
            }
        }
        let res = self.expr(target, out)?;
        let val = res.val.clone();
        if val.owns == Owns::Yes {
            self.note_value_freed(&val, &target.ty);
            self.pieces_gone(val.pieces, span);
            let expr = self.spill(res.expr, out);
            self.drop_loaded(&expr, out);
            return Ok(());
        }
        if val.loans.iter().any(|l| self.is_arena(l.root)) {
            return Err(self.arena_free_error(target, span));
        }
        if let Some(slot) = direct_local(target) {
            return self.free_local(slot, target, res, span, out);
        }
        if let Some(owned) = self.field_of(target) {
            if !owned {
                self.note_raw_take(&val);
                self.note_unchecked(&val, target, true);
            }
            if owned && self.object_in_arena(target)? {
                return Err(self.arena_free_error(target, span));
            }
            if owned || val.tied().next().is_none() {
                return self.free_field(target, res, out);
            }
        }
        if val.literal || val.tied().next().is_some() {
            return Err(self.free_borrowed_error(target, &val, span));
        }
        self.note_raw_take(&val);
        self.note_unchecked(&val, target, true);
        let expr = self.spill(res.expr, out);
        self.drop_loaded(&expr, out);
        Ok(())
    }

    /// For `a.b`: is the field owned by its object?
    fn field_of(&self, expr: &TExpr) -> Option<bool> {
        match &expr.kind {
            TExprKind::FieldLoad { base, offset, .. } if !self.ctx.types.is_aggregate(&base.ty) => {
                Some(self.ctx.types.owns_field(&base.ty, *offset))
            }
            TExprKind::Cast { expr, .. } => self.field_of(expr),
            _ => None,
        }
    }

    fn object_in_arena(&mut self, field: &TExpr) -> Result<bool, CompileError> {
        match &field.kind {
            TExprKind::FieldLoad { base, .. } => self.in_arena(base),
            TExprKind::Cast { expr, .. } => self.object_in_arena(expr),
            _ => Ok(false),
        }
    }

    fn free_local(
        &mut self,
        slot: usize,
        target: &TExpr,
        res: Res,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        let old = self.state.slot(slot);
        let borrowed = old.literal || old.tied().next().is_some();
        if borrowed && (old.is_owned() || !self.consume_param(target, &res.val)) {
            return Err(self.free_borrowed_error(target, &old, span));
        }
        self.note_raw_take(&old);
        if !borrowed {
            self.note_unchecked(&old, target, true);
        }
        let expr = match old.owns {
            Owns::Yes => self.slots.load(slot, span),
            _ => self.spill(res.expr, out),
        };
        self.drop_loaded(&expr, out);
        out.push(self.clear_slot(slot, span));
        if let Some(&hidden) = self.hidden.get(&slot) {
            out.push(self.clear_slot(hidden, span));
        }
        self.note_slot_freed(slot);
        self.taken_gone(slot, Cause::Freed, span);
        self.end_root(slot, Cause::Freed, span);
        let gone = Gone { freed: true, span, always: true };
        self.state.set(slot, Val { gone: Some(gone), ..Val::none() });
        self.end_copies(old.id, span);
        Ok(())
    }

    /// Other variables with the same plain pointer must not be used either.
    fn end_copies(&mut self, id: u32, span: Span) {
        if id == 0 {
            return;
        }
        for slot in 0..self.func.slot_types.len() {
            let val = self.state.slot(slot);
            if val.id == id && val.gone.is_none() {
                self.state.slot_mut(slot).gone = Some(Gone { freed: true, span, always: true });
            }
        }
    }

    /// Frees the field and leaves it empty, so the object can still be dropped.
    fn free_field(
        &mut self,
        target: &TExpr,
        res: Res,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        let place = self.owned_place(target);
        let holder = match (&target.kind, place) {
            (TExprKind::FieldLoad { base, offset, .. }, None) => Some((&**base, *offset, self.peek(base)?)),
            _ => None,
        };
        let taken = self.take_field(target, res, out)?;
        self.note_value_freed(&taken.val, &target.ty);
        if let Some(field) = place {
            self.chain_gone(field, &BTreeSet::new(), Cause::Freed, target.span);
        }
        if let Some((source, offset, object)) = holder {
            self.some_chain_gone(&object, (source, offset, target), (Lost::Whole, &BTreeSet::new()), target.span);
        }
        self.drop_loaded(&taken.expr, out);
        Ok(())
    }

    /// Drops the value of a slot, using the slot's own type unless it is only
    /// a raw address.
    fn drop_loaded(&mut self, expr: &TExpr, out: &mut Vec<TStmt>) {
        let slot = match direct_local(expr) {
            Some(slot) if self.ctx.types.has_drop(&self.slots.types[slot]) => slot,
            _ => {
                let mut expr = expr.clone();
                if !self.ctx.types.has_drop(&expr.ty) {
                    expr = cast(expr, Type::Pointer(Box::new(Type::U8)));
                }
                self.spill(expr, out);
                self.slots.types.len() - 1
            }
        };
        out.extend(self.drop_code(slot));
    }
}
