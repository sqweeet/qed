//! Structs that are stored by value and own memory: `struct Row { own name: str; }`.
//!
//! Such a struct is an object like the one behind a pointer, but it lies in a
//! variable, in a field or in an element. That place owns it. Every other value
//! is a copy, which shares its strings, slices and pointers with the original.
//! A copy can be read while the original keeps these parts, and it must not
//! replace or give away any of them.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::build::{empty_slice, int, null, store_field, variant};
use super::super::summary::Summary;
use super::super::types::TyId;
use super::super::value::{Loan, Owns, Reach, Root, Val};
use super::super::walk::direct_local;
use super::stmt::is_constant;
use super::{Analyzer, Res};

impl Analyzer<'_> {
    /// The value of a struct that was read. The loans of the place itself say
    /// that its parts may change, those of a copy say that they must not.
    pub(super) fn copied(&mut self, mut val: Val, ty: &Type) -> Val {
        if val.is_owned() || !self.ctx.types.is_owner(ty) {
            return val;
        }
        val.id = self.fresh_id();
        for loan in std::mem::take(&mut val.loans) {
            let is_place = loan.reach == Reach::Whole && !self.is_arena(loan.root);
            val.add_loan(if is_place { Loan { reach: Reach::Inside, field: None, ..loan } } else { loan });
        }
        val
    }

    /// Evaluates an object whose field is read.
    pub(super) fn object(&mut self, expr: &TExpr, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        match expr.kind {
            TExprKind::LoadLocal(slot) if self.ctx.types.is_owner(&expr.ty) => self.load_local(slot, expr),
            _ => self.operand(expr, out),
        }
    }

    /// What a variable holds, for code that asks whether it is a parameter.
    pub(super) fn source_val(&self, source: &TExpr, val: &Val) -> Val {
        match direct_local(source) {
            Some(slot) if self.ctx.types.is_owner(&source.ty) => Val::clone(&self.state.slot(slot)),
            _ => val.clone(),
        }
    }

    /// A struct passed by value stays as it is while the call runs. If it is a
    /// variable, the callee's borrows of its fields are known exactly.
    pub(super) fn exact_arg(&mut self, source: &TExpr, val: &mut Val) -> Result<(), CompileError> {
        if let Some(slot) = direct_local(source).filter(|_| self.ctx.types.is_owner(&source.ty) && !val.is_owned()) {
            *val = self.load_local(slot, source)?.val;
        }
        Ok(())
    }

    /// Does this expression name the place that owns the struct?
    pub(super) fn is_place(&self, expr: &TExpr) -> bool {
        match &expr.kind {
            TExprKind::LoadLocal(slot) => self.state.slot(*slot).owns != Owns::No || self.in_arena_slot(*slot),
            TExprKind::FieldLoad { base, .. } => !base.ty.is_value_struct() || self.is_place(base),
            TExprKind::IndexLoad { .. } => true,
            _ => false,
        }
    }

    fn in_arena_slot(&self, slot: usize) -> bool {
        self.state.slot(slot).loans.iter().any(|l| self.is_arena(l.root))
    }

    /// A part of `object` gets another owner or value. `what` tells how.
    pub(super) fn check_place(&self, object: &TExpr, what: &str, span: Span) -> Result<(), CompileError> {
        if !self.ctx.types.is_owner(&object.ty) || self.is_place(object) {
            return Ok(());
        }
        Err(self.copy_change_error(object, what, span))
    }

    /// A method must not replace a part of a copy.
    pub(super) fn check_method(
        &self,
        object: &TExpr,
        index: usize,
        summary: Option<&Summary>,
        callee: &str,
    ) -> Result<(), CompileError> {
        let effect = summary.and_then(|s| s.params.get(index));
        if effect.is_some_and(|e| !e.releases.is_empty() || !e.drops.is_empty() || !e.cuts.is_empty()) {
            self.check_place(object, &format!("'{callee}' changes what the struct owns"), object.span)?;
        }
        Ok(())
    }

    /// The same for a pointer to a copy, which a method can return or store.
    pub(super) fn note_copy_change(&mut self, at: &Loan, types: &[TyId], span: Span) {
        let Root::Slot(slot) = at.root else { return };
        let ty = &self.slots.types[slot];
        if self.state.slot(slot).owns != Owns::No || self.in_arena_slot(slot) || !self.ctx.types.is_owner(ty) {
            return;
        }
        let parts = self.ctx.types.shared_parts(self.ctx.types.id(ty));
        if types.iter().any(|ty| parts.binary_search(ty).is_ok()) {
            let copy = self.slots.load(slot, span);
            let error = self.copy_change_error(&copy, "a part of it cannot be replaced through a pointer either", span);
            self.broken_copy.get_or_insert(error);
        }
    }

    /// The same place, written so that evaluating it again finds the same
    /// struct and runs nothing twice.
    pub(super) fn settled(&mut self, place: TExpr, out: &mut Vec<TStmt>) -> TExpr {
        let is_value = |ty: &Type| ty.is_value_aggregate(self.ctx.types.layouts);
        let kind = match place.kind {
            TExprKind::FieldLoad { base, offset, field_ty } => {
                let base = if is_value(&base.ty) { self.settled(*base, out) } else { self.saved(*base, out) };
                TExprKind::FieldLoad { base: Box::new(base), offset, field_ty }
            }
            TExprKind::IndexLoad { base, index, elem_ty, is_slice, check_bounds } => {
                let base = Box::new(self.saved(*base, out));
                let index = Box::new(self.saved(*index, out));
                TExprKind::IndexLoad { base, index, elem_ty, is_slice, check_bounds }
            }
            kind @ TExprKind::LoadLocal(_) => kind,
            kind => return self.spill(TExpr { kind, ..place }, out),
        };
        TExpr { kind, ..place }
    }

    fn saved(&mut self, value: TExpr, out: &mut Vec<TStmt>) -> TExpr {
        if is_constant(&value) { value } else { self.reusable(value, out) }
    }

    /// What stays in a place when its value moves away: null, an empty slice,
    /// because slices are never null, or the empty variant.
    pub(super) fn nothing(&self, source: &TExpr, ty: &Type, span: Span) -> Result<TExpr, CompileError> {
        let types = self.ctx.types;
        Ok(match ty {
            Type::Slice(elem) => empty_slice(elem, span),
            Type::Enum(..) if types.is_data_enum(ty) => {
                let from_tuple = matches!(&source.kind, TExprKind::FieldLoad { base, .. }
                    if direct_local(base).is_some_and(|slot| self.is_tuple_var(slot)));
                let Some((tag, payload)) = types.empty_variant(ty).or(from_tuple.then_some((-1, None))) else {
                    return Err(self.no_empty_variant_error(source, ty, span));
                };
                variant(ty, ty.size_bytes_with(types.layouts), tag, payload, span)
            }
            Type::Struct(Some(module), name) => {
                let struct_key = format!("{module}::{name}");
                let layout = &types.layouts[&struct_key];
                let mut field_inits = Vec::with_capacity(layout.fields.len());
                for (_, field, at) in &layout.fields {
                    field_inits.push((*at, field.clone(), self.nothing(source, field, span)?));
                }
                let kind =
                    TExprKind::NewStruct { struct_key, size_bytes: layout.size_bytes, field_inits, arena_slot: None };
                TExpr { kind, ty: ty.clone(), span }
            }
            Type::Bool => TExpr { kind: TExprKind::BoolLit(false), ty: Type::Bool, span },
            Type::Float | Type::F32 => TExpr { kind: TExprKind::FloatLit(0.0), ty: ty.clone(), span },
            Type::Int | Type::U8 | Type::Narrow(_) | Type::Enum(..) => TExpr { ty: ty.clone(), ..int(0, span) },
            _ => null(ty.clone(), span),
        })
    }

    /// Makes the later drop of a variable do nothing. It is not read again.
    pub(super) fn clear_parts(&self, whole: &TExpr) -> Vec<TStmt> {
        let types = self.ctx.types;
        let mut out = Vec::new();
        for (at, ty) in types.pointee(&whole.ty).into_iter().flat_map(|l| &l.owned_fields) {
            if types.is_owner(ty) {
                let part = super::super::build::field(whole.clone(), *at, ty.clone());
                out.extend(self.clear_parts(&part));
            } else if types.is_data_enum(ty) {
                out.push(store_field(whole.clone(), *at, int(-1, whole.span)));
            } else if types.has_drop(ty) {
                out.push(store_field(whole.clone(), *at, null(ty.clone(), whole.span)));
            }
        }
        out
    }

    /// A variable cannot own its struct on some paths only: replacing a part of
    /// it would need to know the answer.
    pub(super) fn check_owners(&self) -> Result<(), CompileError> {
        let mixed = |slot: &&usize| self.ctx.types.is_owner(&self.slots.types[**slot]);
        let Some(&slot) = self.plan.partly_owned.iter().find(mixed) else { return Ok(()) };
        let mut span = None;
        for stmt in &self.func.body {
            find_store(stmt, slot, &mut span);
        }
        Err(self.mixed_struct_error(slot, span.unwrap_or(self.func.span)))
    }

    fn copy_change_error(&self, object: &TExpr, what: &str, span: Span) -> CompileError {
        let place = self.quoted_place(object);
        let param = direct_local(object).and_then(|slot| self.func.params.iter().find(|p| p.1 == slot));
        let hint = match (param, direct_local(object)) {
            (Some((name, ..)), _) => format!("take the parameter as `own {name}`, or as a pointer `{name}: *{}`", object.ty),
            (_, Some(_)) => {
                "change the original in its place, like `rows[i].name = ...`, or take it out of there with `move`".to_string()
            }
            _ => "store the value in a variable first".to_string(),
        };
        self.error("E0406", span, format!("{place} is only a copy of a struct with another owner: {what}"), hint)
    }

    pub(super) fn copy_take_error(&self, source: &TExpr, target: &str, span: Span) -> CompileError {
        let place = self.quoted_place(source);
        self.error(
            "E0406",
            span,
            format!("{place} is only a copy of a struct with another owner, so it cannot be given to {target}"),
            "take the struct out of its place with `move`, or give a full copy of it with `.clone()`".to_string(),
        )
    }

    fn mixed_struct_error(&self, slot: usize, span: Span) -> CompileError {
        let name = self.slot_name(slot);
        self.error(
            "E0406",
            span,
            format!("{name} gets a new struct on some paths, but only a copy of another one on others"),
            "give it a struct of its own on every path, with `move` where it comes from another place".to_string(),
        )
    }
}

/// The first place where the variable gets a value.
fn find_store(stmt: &TStmt, slot: usize, found: &mut Option<Span>) {
    let mut inside = |body: &[TStmt]| body.iter().for_each(|s| find_store(s, slot, found));
    match stmt {
        TStmt::StoreLocal { slot: to, span, .. } if *to == slot => {
            found.get_or_insert(*span);
        }
        TStmt::If { then_body, else_body, .. } => {
            inside(then_body);
            inside(else_body.as_deref().unwrap_or_default());
        }
        TStmt::While { body, .. } | TStmt::For { body, .. } | TStmt::Arena { body, .. } | TStmt::Block(body) => {
            inside(body);
        }
        _ => {}
    }
}
