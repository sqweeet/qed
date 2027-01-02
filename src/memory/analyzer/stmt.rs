//! Statements without loops and stores into memory.

use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type, TUPLE_VAR};

use super::super::build::{compare, field, int, null, store, store_field, when};
use super::super::state::{end_loans_of, Except};
use super::super::value::{Cause, Dead, Gone, Owns, Root, Val};
use super::super::walk::direct_local;
use super::borrow::RootGone;
use super::scope::Exit;
use super::{Analyzer, Res};

impl<'a> Analyzer<'a> {
    pub(super) fn statements(
        &mut self,
        body: &'a [TStmt],
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        for stmt in body {
            if !self.state.live {
                break;
            }
            self.statement(stmt, out)?;
            if let Some(error) = self.broken_copy.take() {
                return Err(error);
            }
        }
        Ok(())
    }

    pub(super) fn statement(
        &mut self,
        stmt: &'a TStmt,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        let mark = self.temps_mark();
        self.check_wait(stmt);
        self.settle_pieces();
        if let TStmt::StoreLocal { span, .. }
        | TStmt::StoreField { span, .. }
        | TStmt::StoreIndex { span, .. }
        | TStmt::Expr(TExpr { span, .. }) = stmt
        {
            self.now = if span.end == 0 { self.now } else { *span };
        }
        match stmt {
            TStmt::StoreLocal { slot, value, span } => self.store_local(*slot, value, *span, out)?,
            TStmt::StoreField { base, offset, field_ty, value, span } => {
                self.store_field(base, *offset, field_ty, value, *span, out)?
            }
            TStmt::StoreIndex { base, index, elem_ty, is_slice, check_bounds, value, span } => {
                let shape = (elem_ty, *is_slice, *check_bounds);
                self.store_index(base, index, shape, value, *span, out)?
            }
            TStmt::Expr(expr) => {
                let res = self.expr(expr, out)?;
                let res = self.keep_temp(res, out);
                // `free` and saved results leave nothing to evaluate.
                if !matches!(res.expr.kind, TExprKind::IntLit(_) | TExprKind::LoadLocal(_)) {
                    out.push(TStmt::Expr(res.expr));
                }
            }
            TStmt::Prove { cond, raw_text, message, runtime_failure, relies_on, span, emit_runtime_check } => {
                let cond = if *emit_runtime_check {
                    self.operand(cond, out)?.expr
                } else {
                    // Proved: checked for dead values, but never evaluated.
                    self.trial(|this| this.operand(cond, &mut Vec::new()))?;
                    cond.clone()
                };
                out.push(TStmt::Prove {
                    cond,
                    raw_text: raw_text.clone(),
                    message: message.clone(),
                    runtime_failure: runtime_failure.clone(),
                    relies_on: relies_on.clone(),
                    span: *span,
                    emit_runtime_check: *emit_runtime_check,
                });
            }
            TStmt::Assert { cond, message, location, span } => {
                let cond = self.operand(cond, out)?.expr;
                let (message, location) = (message.clone(), location.clone());
                out.push(TStmt::Assert { cond, message, location, span: *span });
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                self.branch(cond, then_body, else_body.as_deref(), out)?
            }
            TStmt::While { .. } | TStmt::For { .. } => self.loop_statement(stmt, out)?,
            TStmt::Return { value, span, runtime_ensures } => {
                self.return_value(value.as_ref(), *span, runtime_ensures, out)?
            }
            TStmt::Break | TStmt::Continue => self.loop_exit(stmt, out)?,
            TStmt::Defer { stmt, .. } => {
                let scope = self.scopes.last_mut().expect("a function scope");
                scope.exits.push(Exit::Run(stmt));
            }
            TStmt::Arena { arena_slot, body, span } => {
                let mut inner = vec![store(*arena_slot, null(Type::Ptr, *span))];
                self.open_scope(false);
                self.arenas.insert(*arena_slot);
                let depth = self.scopes.len() - 1;
                self.declared.insert(*arena_slot, depth);
                self.scopes[depth].exits.push(Exit::EndArena(*arena_slot));
                self.statements(body, &mut inner)?;
                self.close_scope(&mut inner)?;
                out.push(TStmt::Block(inner));
            }
            TStmt::Block(body) => {
                let body = self.block(body)?;
                self.apply_cleared();
                out.push(TStmt::Block(body));
            }
            other => out.push(other.clone()),
        }
        self.drop_temps(mark, out);
        Ok(())
    }

    /// Evaluates a condition and frees its temporaries before the branch.
    pub(super) fn condition(&mut self, cond: &TExpr, out: &mut Vec<TStmt>) -> Result<TExpr, CompileError> {
        let mark = self.temps_mark();
        let mut value = self.operand(cond, out)?.expr;
        if self.has_temps(mark) {
            value = self.spill(value, out);
            self.drop_temps(mark, out);
        }
        Ok(value)
    }

    fn branch(
        &mut self,
        cond: &TExpr,
        then_body: &'a [TStmt],
        else_body: Option<&'a [TStmt]>,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        let (if_so, if_not) = (self.null_fields(cond, true), self.null_fields(cond, false));
        let source = cond;
        let nulls = (self.nulls_if(cond, true), self.nulls_if(cond, false));
        let slots = (self.null_slots(cond, true), self.null_slots(cond, false));
        let cond = self.condition(cond, out)?;
        let mut before = self.state.clone();
        before.learn_null_slots(&slots.1);
        self.state.learn_null_slots(&slots.0);
        before.learn_nulls(nulls.1);
        self.state.learn_nulls(nulls.0);
        self.state.absent.extend(null_local(source, true));
        before.absent.extend(null_local(source, false));
        before.empty.extend(if_not);
        self.state.empty.extend(if_so);
        let then_out = self.block(then_body)?;
        let after_then = std::mem::replace(&mut self.state, before);
        let else_out = match else_body {
            Some(body) => Some(self.block(body)?),
            None => None,
        };
        self.join_state(&after_then);
        out.push(when(cond, then_out, else_out));
        Ok(())
    }

    /// Joins another path into the current state.
    pub(super) fn join_state(&mut self, other: &super::State) {
        self.state.join(other, &mut self.wanted.partly_owned);
    }

    fn store_local(
        &mut self,
        slot: usize,
        value: &TExpr,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        let first = !self.declared.contains_key(&slot);
        self.state.nulls.retain(|(root, _)| *root != slot);
        self.state.names.retain(|(name, (root, _))| *name != slot && *root != slot);
        if first && matches!(value.kind, TExprKind::Move { slot: from } if from == slot) {
            // The checker marks here where a slot begins that branches fill.
            self.declare(slot);
            self.state.set(slot, Val::none());
            if let Some(&hidden) = self.hidden.get(&slot) {
                out.push(self.clear_slot(hidden, span));
            }
            return Ok(());
        }
        if !first && matches!(value.kind, TExprKind::LoadLocal(from) if from == slot) {
            // `a = a` keeps the value, which still has to be there.
            return self.operand(value, out).map(|_| ());
        }
        let ty = self.slots.types[slot].clone();
        let Res { expr, val } = match self.moved_payload(value, out)? {
            Some(res) => res,
            None => {
                let made = self.expr(value, out)?;
                self.own_copy(slot, made)
            }
        };
        if first {
            self.declare(slot);
        }
        if !self.ctx.types.tracks(&ty) {
            // A pointer cast to an integer keeps nothing alive.
            let expr = self.keep_temp(Res { expr, val }, out).expr;
            out.push(store(slot, expr));
            return Ok(());
        }
        let Res { expr, val } = if self.plan.copied.contains(&slot) && !val.is_owned() {
            Res { expr: self.copy_string(expr), val: Val::owned() }
        } else {
            Res { expr, val }
        };
        self.check_arena_escape(slot, &val, span)?;

        let old = self.state.slot(slot);
        let mut val = Rc::new(val);
        let mut expr = expr;
        if !first && old.is_owned() {
            let root = Root::Slot(slot);
            let dead = Rc::new(Dead { owner: self.root_name(root), cause: Cause::Replaced, span });
            end_loans_of(&mut val, Root::Holder, &RootGone(root), &dead, false);
            if val.dead.is_some() && ty == Type::Str {
                // `s = longer(s, t)`: the new string may be the old one.
                expr = self.copy_string(expr);
                val = Rc::new(Val::owned());
            }
            if val.dead.is_some() || val.held.iter().any(|h| h.dead.is_some()) {
                return Err(self.replaced_owner_error(slot, value, span));
            }
            self.leave_behind(root);
            self.end_loans(&RootGone(root), &dead, Except::default());
            self.unroot(root);
            if !is_constant(&expr) {
                expr = self.spill(expr, out);
            }
            self.drop_owner(slot, out);
        }
        out.push(store(slot, expr));
        if let Some(&hidden) = self.hidden.get(&slot) {
            if val.is_owned() {
                out.push(store(hidden, self.slots.load(slot, span)));
            }
            if val.owns == Owns::No && val.text {
                out.extend(self.keep_text(hidden, span));
            } else if val.owns == Owns::No {
                out.push(self.clear_slot(hidden, span));
            }
        }
        let mut val = Rc::unwrap_or_clone(val);
        if val.is_owned() || val.id == 0 {
            val.id = self.fresh_id();
        }
        val.gone = None;
        self.forget_fields(Root::Slot(slot));
        let above = self.state.above.assigned(slot, self.given(value));
        self.state.set(slot, val);
        self.state.above = above;
        self.note_name(slot, value);
        Ok(())
    }

    /// Leaves only strings in the hidden owner of an enum.
    fn keep_text(&mut self, hidden: usize, span: Span) -> Vec<TStmt> {
        let whole = self.slots.load(hidden, span);
        self.drop_nothing_but_text(&whole, hidden)
    }

    fn drop_nothing_but_text(&mut self, whole: &TExpr, hidden: usize) -> Vec<TStmt> {
        let span = whole.span;
        let Type::Enum(key, _) = &whole.ty else { return Vec::new() };
        let mut out = Vec::new();
        for (tag, payload) in &self.ctx.types.layouts[key].enum_variants {
            let Some(ty) = payload.as_ref().filter(|ty| **ty != Type::Str) else { continue };
            let inside = if self.ctx.types.is_data_enum(ty) {
                self.drop_nothing_but_text(&field(whole.clone(), 8, ty.clone()), hidden)
            } else {
                vec![self.clear_slot(hidden, span)]
            };
            if !inside.is_empty() {
                let active = compare(BinOp::Eq, field(whole.clone(), 0, Type::Int), int(*tag, span));
                out.push(when(active, inside, None));
            }
        }
        out
    }

    /// `let (a, b) = f();` moves the members of an owned tuple into the names.
    fn moved_member(&mut self, value: &TExpr, whole: usize, out: &mut Vec<TStmt>) -> Result<Option<Res>, CompileError> {
        if self.state.slot(whole).owns != Owns::Yes || !self.ctx.types.has_drop(&value.ty) {
            return Ok(None);
        }
        let member = self.expr(value, out)?;
        self.take_field(value, member, out).map(Some)
    }

    /// The program cannot name this tuple, so nothing reads a member twice.
    pub(super) fn is_tuple_var(&self, slot: usize) -> bool {
        self.slots.names[slot].starts_with(TUPLE_VAR)
    }

    /// `match` on an owned enum moves the payload into the arm's variable.
    fn moved_payload(&mut self, value: &TExpr, out: &mut Vec<TStmt>) -> Result<Option<Res>, CompileError> {
        let TExprKind::FieldLoad { base, offset, field_ty } = &value.kind else { return Ok(None) };
        let TExprKind::LoadLocal(matched) = base.kind else { return Ok(None) };
        if self.is_tuple_var(matched) {
            return self.moved_member(value, matched, out);
        }
        let whole = self.state.slot(matched);
        let is_text = *field_ty == Type::Str;
        let types = self.ctx.types;
        let owned = whole.owns == Owns::Yes || whole.text && (is_text || types.is_data_enum(field_ty));
        if !owned
            || *offset != 8
            || self.slots.names[matched] != "__qed_match"
            || !types.is_data_enum(&base.ty)
            || !types.has_drop(field_ty)
        {
            return Ok(None);
        }
        let expr = self.spill(value.clone(), out);
        out.push(store_field(self.slots.load(matched, value.span), 0, int(-1, value.span)));
        let other = whole.is_other_payload(types.id(field_ty));
        let held = if other { Vec::new() } else { whole.held.clone() };
        let val = if whole.owns == Owns::Yes || is_text {
            Val { held, known: whole.known && !whole.raw, pieces: whole.pieces.clone(), ..Val::owned() }
        } else {
            // The inner enum owns its strings and borrows its pointers as well.
            let loans = if other { Vec::new() } else { whole.loans.clone() };
            Val { gone: None, id: 0, loans, held, carriers: None, ..Val::clone(&whole) }
        };
        let gone = Gone { freed: false, span: value.span, always: true };
        self.state.set(matched, Val { gone: Some(gone), ..Val::none() });
        Ok(Some(Res { expr, val }))
    }
}

/// True if evaluating the expression later gives the same result.
pub(super) fn is_constant(expr: &TExpr) -> bool {
    matches!(
        expr.kind,
        TExprKind::IntLit(_)
            | TExprKind::FloatLit(_)
            | TExprKind::BoolLit(_)
            | TExprKind::StrLit(_)
            | TExprKind::EncryptedStr { .. }
            | TExprKind::EncodedInt(_)
            | TExprKind::NullLit
            | TExprKind::FuncRef { .. }
    )
}

/// The variable that is null if `cond` has the value `outcome`.
fn null_local(cond: &TExpr, outcome: bool) -> Option<usize> {
    let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind else { return None };
    let is_null = |e: &TExpr| matches!(e.kind, TExprKind::NullLit);
    match (op, outcome) {
        (BinOp::Eq, true) | (BinOp::Neq, false) if is_null(rhs) => direct_local(lhs),
        (BinOp::Eq, true) | (BinOp::Neq, false) if is_null(lhs) => direct_local(rhs),
        _ => None,
    }
}
