//! Giving a value to a new owner: moves, copies, and `free`.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::build::{empty_slice, field, not_null, null, store, store_field, when};
use super::super::state::Except;
use super::super::types::add_types;
use super::super::value::{Cause, Gone, Owns, Reach, Root, Val};
use super::super::walk::{direct_field, direct_local};
use super::{Analyzer, Res};

/// The place that takes ownership, for messages.
#[derive(Clone, Copy)]
pub(super) enum Taker<'t> {
    Field,
    Element,
    Payload,
    Argument(&'t str),
}

impl Analyzer<'_> {
    /// Makes the value of `source` owned. Strings are copied when somebody
    /// else owns them. Other borrowed values are an error.
    pub(super) fn take(
        &mut self,
        source: &TExpr,
        res: Res,
        taker: Taker,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        let span = source.span;
        self.check_alive(&res.val, span)?;
        if !self.ctx.types.tracks(&res.expr.ty) {
            return Ok(res);
        }
        let mut res = res;
        if let Some(slot) = direct_local(source) {
            if self.state.slot(slot).is_owned() {
                res = self.move_local(slot, &res.expr, span, out)?;
            }
        }
        if res.val.is_owned() {
            // An enum may own its text and still borrow its other payload.
            return match res.val.owns {
                Owns::No if res.val.tied().next().is_some() => {
                    Err(self.borrowed_take_error(source, &res.val, taker, span))
                }
                _ => Ok(Res { val: Val { owns: Owns::Yes, loans: Vec::new(), ..res.val }, ..res }),
            };
        }
        if self.replaced_field.is_some() && direct_field(source) == self.replaced_field {
            return self.take_field(source, res, out);
        }
        let ty = res.expr.ty.clone();
        if res.val.cell && !matches!(taker, Taker::Payload) {
            // Container code moves elements out of its own buffer.
            let types = self.ctx.types.released_with(&ty);
            self.release(&res.val, &types, Cause::Taken, span, Except::default());
            return Ok(Res { expr: res.expr, val: Val::owned() });
        }
        if ty == Type::Str {
            let expr = self.copy_string(res.expr);
            return Ok(Res { expr, val: Val::owned() });
        }
        if !self.ctx.types.has_drop(&ty) {
            return Ok(res);
        }
        if res.val.loans.iter().any(|l| self.is_arena(l.root)) {
            return Err(self.arena_take_error(taker, span));
        }
        if self.consume_param(source, &res.val) {
            return Ok(Res { expr: res.expr, val: Val::owned() });
        }
        if res.val.tied().next().is_some() {
            return Err(self.borrowed_take_error(source, &res.val, taker, span));
        }
        // Null, or a pointer the programmer vouches for.
        self.note_raw_take(&res.val);
        if let Some(slot) = direct_local(source) {
            let gone = Gone { freed: false, span, always: true };
            self.state.slot_mut(slot).gone = Some(gone);
        }
        Ok(Res { expr: res.expr, val: Val::owned() })
    }

    /// The caller may know more about a pointer from a plain field.
    fn note_raw_take(&mut self, val: &Val) {
        for loan in val.loans.iter().filter(|l| l.reach == Reach::Via) {
            if let Root::Param(index) = loan.root {
                add_types(&mut self.summary.params[index].takes_via, &[loan.ty]);
            }
        }
    }

    /// A parameter given away as a whole becomes an owned parameter.
    pub(super) fn consume_param(&mut self, source: &TExpr, val: &Val) -> bool {
        let Some(slot) = direct_local(source) else { return false };
        let Some(index) = self.func.params.iter().position(|p| p.1 == slot) else { return false };
        let whole = |l: &super::Loan| l.root == Root::Param(index) && l.reach == Reach::Whole;
        if val.loans.len() != 1 || !whole(&val.loans[0]) {
            return false;
        }
        self.wanted.consumed[index] = true;
        self.summary.params[index].consumes = true;
        true
    }

    /// Moves a local out and leaves null behind, so later drops do nothing.
    /// `expr` is the load of the slot, perhaps inside casts.
    pub(super) fn move_local(
        &mut self,
        slot: usize,
        expr: &TExpr,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        self.check_usable(slot, span)?;
        let old = self.state.slot(slot);
        let ty = self.slots.types[slot].clone();
        let temp = self.slots.add("__moved", ty.clone());
        let taken = self.slots.load(temp, span);
        if old.owns == Owns::Maybe {
            self.move_partly_owned(slot, temp, span, out)?;
        } else {
            out.push(store(temp, self.slots.load(slot, span)));
        }
        out.push(self.clear_slot(slot, span));
        if let Some(&hidden) = self.hidden.get(&slot) {
            out.push(self.clear_slot(hidden, span));
        }
        self.end_root(slot, Cause::Moved, span);
        let gone = Gone { freed: false, span, always: true };
        self.state.set(slot, Val { gone: Some(gone), ..Val::none() });

        let mut expr = expr.clone();
        replace_inside_casts(&mut expr, &taken);
        let mut val = Val { id: self.fresh_id(), gone: None, dead: None, ..Val::clone(&old) };
        if old.owns != Owns::No {
            val = Val { owns: Owns::Yes, loans: Vec::new(), raw: false, literal: false, ..val };
        }
        Ok(Res { expr, val })
    }

    /// The slot owns its value on some paths. A string is copied on the others.
    fn move_partly_owned(
        &mut self,
        slot: usize,
        temp: usize,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        let val = self.state.slot(slot);
        let load = self.slots.load(slot, span);
        if load.ty != Type::Str {
            if val.tied().next().is_some() {
                return Err(self.partly_owned_error(slot, &val, span));
            }
            out.push(store(temp, load));
            return Ok(());
        }
        let copy = self.copy_string(load.clone());
        // Without a hidden owner this attempt is thrown away.
        let owner = self.hidden.get(&slot).copied().unwrap_or(slot);
        let owner = self.slots.load(owner, span);
        out.push(when(
            not_null(owner.clone()),
            vec![store(temp, owner)],
            Some(vec![store(temp, copy)]),
        ));
        Ok(())
    }

    /// `move a.b`: takes the value out of an owned field and leaves null, or
    /// an empty slice, because slices are never null.
    pub(super) fn take_field(
        &mut self,
        source: &TExpr,
        res: Res,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        let span = source.span;
        let mut place = &res.expr;
        while let TExprKind::Cast { expr, .. } = &place.kind {
            place = expr;
        }
        let TExprKind::FieldLoad { base, offset, field_ty } = &place.kind else { return Ok(res) };
        let holder = direct_local(base);
        let shared = self.in_arena(base)?;
        let object = self.reusable((**base).clone(), out);
        let (offset, field_ty) = (*offset, field_ty.clone());
        let taken = self.spill(field(object.clone(), offset, field_ty.clone()), out);
        let mut expr = res.expr;
        replace_inside_casts(&mut expr, &taken);
        let nothing = match &field_ty {
            Type::Slice(elem) => empty_slice(elem, span),
            _ => null(field_ty.clone(), span),
        };
        out.push(store_field(object, offset, nothing));
        if shared {
            // The field of an arena object only refers to its value.
            return Ok(Res { expr, val: Val { id: self.fresh_id(), ..res.val } });
        }

        let types = self.ctx.types.released_with(&field_ty);
        let held = res.val.tied().flat_map(|l| self.state.root(l.root).held.clone()).collect::<Vec<_>>();
        // The object itself stays: it cannot be a part of its own field.
        let except = match holder {
            Some(slot) => Except { slot: Some(slot), id: self.state.slot(slot).id },
            None => Except::default(),
        };
        self.release(&res.val, &types, Cause::Taken, span, except);
        let mut val = Val { id: self.fresh_id(), ..Val::owned() };
        for entry in held.into_iter().filter(|h| h.offset.is_none()) {
            val.hold(entry);
        }
        Ok(Res { expr, val })
    }

    /// True if the object behind these plain loads is in an arena.
    fn in_arena(&mut self, object: &TExpr) -> Result<bool, CompileError> {
        let val = self.peek(object)?;
        let count = val.loans.iter().filter(|l| self.is_arena(l.root)).count();
        if count > 0 && (count < val.loans.len() || val.raw) {
            return Err(self.maybe_arena_error(object));
        }
        Ok(count > 0)
    }

    fn peek(&mut self, object: &TExpr) -> Result<Val, CompileError> {
        match &object.kind {
            TExprKind::LoadLocal(slot) => Ok(self.load_local(*slot, object)?.val),
            TExprKind::FieldLoad { base, offset, field_ty } => {
                let base = Res { expr: (**base).clone(), val: self.peek(base)? };
                self.load_field(&base, *offset, field_ty, object.span)
            }
            TExprKind::Cast { expr, .. } => self.peek(expr),
            _ => Ok(Val::none()),
        }
    }

    /// A load that can be repeated without repeating the work.
    pub(super) fn reusable(&mut self, expr: TExpr, out: &mut Vec<TStmt>) -> TExpr {
        match expr.kind {
            TExprKind::LoadLocal(_) => expr,
            _ => self.spill(expr, out),
        }
    }

    pub(super) fn free(&mut self, target: &TExpr, span: Span, out: &mut Vec<TStmt>) -> Result<(), CompileError> {
        if let Some(slot) = direct_local(target) {
            if let Some(gone) = self.state.slot(slot).gone {
                return Err(self.free_gone_error(slot, gone, span));
            }
            if self.state.slot(slot).dead.is_some() {
                return Err(self.free_dead_error(slot, span));
            }
        }
        let res = self.expr(target, out)?;
        let val = res.val.clone();
        if val.owns == Owns::Yes {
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
        let expr = match old.owns {
            Owns::Yes => self.slots.load(slot, span),
            _ => self.spill(res.expr, out),
        };
        self.drop_loaded(&expr, out);
        out.push(self.clear_slot(slot, span));
        if let Some(&hidden) = self.hidden.get(&slot) {
            out.push(self.clear_slot(hidden, span));
        }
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
        let taken = self.take_field(target, res, out)?;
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
                    expr = super::super::build::cast(expr, Type::Pointer(Box::new(Type::U8)));
                }
                self.spill(expr, out);
                self.slots.types.len() - 1
            }
        };
        out.extend(self.drop_code(slot));
    }
}

fn replace_inside_casts(expr: &mut TExpr, with: &TExpr) {
    match &mut expr.kind {
        TExprKind::Cast { expr, .. } => replace_inside_casts(expr, with),
        _ => *expr = with.clone(),
    }
}
