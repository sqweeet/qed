//! Puts the statements that an expression needs (see `value.rs`) in front of
//! the statement that uses it.
//!
//! Operands run from left to right, so everything to the left of such an
//! expression is saved first. The right side of `&&` and `||` moves into an
//! `if`, and the condition of a `while` into the loop.
use crate::sema::ir::*;
use crate::sema::visit::{expr_mut, exprs_mut, operands_mut, stores_into};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::value::{each_store, is_declare};
use super::FnChecker;

impl FnChecker<'_> {
    pub fn lift(&mut self, body: Vec<TStmt>) -> Vec<TStmt> {
        if self.setups.is_empty() {
            return body;
        }
        let mut out = Vec::with_capacity(body.len());
        body.into_iter().for_each(|stmt| self.lift_stmt(stmt, &mut out));
        out
    }

    fn lift_stmt(&mut self, mut stmt: TStmt, out: &mut Vec<TStmt>) {
        if let TStmt::StoreLocal { slot, value: TExpr { kind: TExprKind::Move { slot: from }, .. }, .. } = stmt {
            if self.setups.contains_key(&from) && (slot > from || !self.defers(from)) {
                return self.fill_variable(slot, from, out);
            }
        }
        if let TStmt::Return { value: Some(TExpr { kind: TExprKind::Move { slot: from }, .. }), .. } = stmt {
            if self.setups.get(&from).is_some_and(|setup| is_declare(&setup[0])) {
                return self.return_branches(from, out);
            }
        }
        match &mut stmt {
            TStmt::StoreLocal { value: e, .. }
            | TStmt::Expr(e)
            | TStmt::Prove { cond: e, .. }
            | TStmt::Assert { cond: e, .. } => self.lift_expr(e, out),
            TStmt::StoreField { base, value, .. } => self.lift_store(base, None, value, out),
            TStmt::StoreIndex { base, index, value, .. } => self.lift_store(base, Some(index), value, out),
            TStmt::If { cond, then_body, else_body, .. } => {
                self.lift_expr(cond, out);
                self.lift_body(then_body);
                else_body.iter_mut().for_each(|body| self.lift_body(body));
            }
            TStmt::While { cond, body, span, .. } => {
                let mut setup = Vec::new();
                self.lift_expr(cond, &mut setup);
                self.lift_body(body);
                if !setup.is_empty() {
                    let run = std::mem::replace(cond, expr(TExprKind::BoolLit(true), Type::Bool, *span));
                    let stop = expr(TExprKind::Unary { op: UnaryOp::Not, expr: Box::new(run) }, Type::Bool, *span);
                    setup.push(TStmt::If { cond: stop, then_body: vec![TStmt::Break], else_body: None, span: *span });
                    body.splice(0..0, setup);
                }
            }
            // The checker allows no setup in the condition and the step.
            TStmt::For { init, body, .. } => {
                if let Some(first) = init {
                    let mut setup = Vec::new();
                    self.lift_stmt(std::mem::replace(first, TStmt::Break), &mut setup);
                    **first = setup.pop().expect("the statement itself");
                    out.append(&mut setup);
                }
                self.lift_body(body);
            }
            TStmt::Return { value, .. } => value.iter_mut().for_each(|e| self.lift_expr(e, out)),
            TStmt::Defer { stmt: inner, .. } => {
                let mut body = Vec::new();
                self.lift_stmt(std::mem::replace(inner, TStmt::Break), &mut body);
                **inner = if body.len() == 1 { body.remove(0) } else { TStmt::Block(body) };
            }
            TStmt::Arena { body, .. } | TStmt::Block(body) => self.lift_body(body),
            TStmt::Break
            | TStmt::Continue
            | TStmt::ArenaDestroy { .. }
            | TStmt::DropPtr { .. }
            | TStmt::DropSlice { .. }
            | TStmt::StateMachine { .. } => {}
        }
        out.push(stmt);
    }

    /// `x = if ...`: the branches store into `x` itself. The store is the last
    /// thing they do, so the statements before it still see the old value.
    fn fill_variable(&mut self, slot: usize, from: usize, out: &mut Vec<TStmt>) {
        let mut setup = self.setups.remove(&from).expect("it waits");
        each_store(&mut setup, from, &mut |store| {
            let begins = is_declare(store);
            let TStmt::StoreLocal { slot: to, value, .. } = store else { return };
            *to = slot;
            if begins {
                value.kind = TExprKind::Move { slot };
            }
        });
        // `let` comes after its value, so its slot is younger. All other
        // variables are already there, also those that an outer value fills.
        let begins = slot > from && self.filled.insert(slot);
        if !begins && is_declare(&setup[0]) {
            setup.remove(0);
        }
        setup.into_iter().for_each(|stmt| self.lift_stmt(stmt, out));
    }

    /// `return if ...`: every branch returns its own value.
    fn return_branches(&mut self, from: usize, out: &mut Vec<TStmt>) {
        let mut setup = self.setups.remove(&from).expect("it waits");
        setup.remove(0);
        each_store(&mut setup, from, &mut |store| {
            let TStmt::StoreLocal { value, span, .. } = store else { return };
            let value = Some(std::mem::replace(value, expr(TExprKind::NullLit, Type::Null, *span)));
            *store = TStmt::Return { value, span: *span, runtime_ensures: Vec::new() };
        });
        setup.into_iter().for_each(|stmt| self.lift_stmt(stmt, out));
    }

    /// A deferred statement runs after the value is known, but must not see it.
    fn defers(&self, from: usize) -> bool {
        fn any(stmts: &[TStmt]) -> bool {
            stmts.iter().any(|stmt| match stmt {
                TStmt::Defer { .. } => true,
                TStmt::Block(body) => any(body),
                TStmt::If { then_body, else_body, .. } => any(then_body) || else_body.as_deref().is_some_and(any),
                _ => false,
            })
        }
        any(&self.setups[&from])
    }

    fn lift_body(&mut self, body: &mut Vec<TStmt>) {
        *body = self.lift(std::mem::take(body));
    }

    /// The indices of the target run first, then the value, then the path to
    /// the object, see `place.rs`.
    fn lift_store(&mut self, base: &mut TExpr, index: Option<&mut TExpr>, value: &mut TExpr, out: &mut Vec<TStmt>) {
        let late = self.waits(value) || self.waits(base);
        self.lift_indices(base, late, out);
        if let Some(index) = index {
            self.lift_operand(index, late, out);
        }
        let after = self.waits(base);
        self.lift_operand(value, after, out);
        self.lift_expr(base, out);
    }

    fn lift_indices(&mut self, place: &mut TExpr, late: bool, out: &mut Vec<TStmt>) {
        match &mut place.kind {
            TExprKind::FieldLoad { base, .. }
            | TExprKind::SlicePtr { slice: base }
            | TExprKind::Cast { expr: base, .. } => self.lift_indices(base, late, out),
            TExprKind::IndexLoad { base, index, .. } => {
                self.lift_indices(base, late, out);
                self.lift_operand(index, late, out);
            }
            _ => {}
        }
    }

    fn lift_operand(&mut self, operand: &mut TExpr, save: bool, out: &mut Vec<TStmt>) {
        self.lift_expr(operand, out);
        if save {
            self.save_operand(operand, out);
        }
    }

    fn lift_expr(&mut self, e: &mut TExpr, out: &mut Vec<TStmt>) {
        if !self.waits(e) {
            return;
        }
        if let TExprKind::Move { slot } = e.kind {
            let setup = self.setups.remove(&slot).expect("it waits");
            return setup.into_iter().for_each(|stmt| self.lift_stmt(stmt, out));
        }
        if let TExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } = &mut e.kind {
            if self.waits(rhs) {
                let op = *op;
                self.lift_expr(lhs, out);
                let (lhs, mut rhs) = (take(lhs), take(rhs));
                *e = self.lift_short_circuit(op, lhs, &mut rhs, out);
                return;
            }
        }
        let (mut count, mut last) = (0, 0);
        operands_mut(e, &mut |operand| {
            if self.waits(operand) {
                last = count;
            }
            count += 1;
        });
        let addressed = self.passes_address(e);
        let kept = self.kept_operands(e, last);
        let mut at = 0;
        operands_mut(e, &mut |operand| {
            if at <= last {
                self.lift_expr(operand, out);
            }
            if at < last && !kept[at] {
                if at == 0 && addressed {
                    self.save_place(operand, out);
                } else {
                    self.save_operand(operand, out);
                }
            }
            at += 1;
        });
    }

    /// Which operands before `last` are variables that the statements of the
    /// later operands leave alone? They need no copy, so they can still be given
    /// away.
    fn kept_operands(&mut self, e: &mut TExpr, last: usize) -> Vec<bool> {
        if last == 0 {
            return Vec::new();
        }
        let mut slots = Vec::new();
        let mut waiting = Vec::new();
        operands_mut(e, &mut |operand| {
            slots.push(match operand.kind {
                TExprKind::LoadLocal(slot) => Some((slot, operand.ty.is_value_struct())),
                _ => None,
            });
            waiting.push(self.waiting_in(operand));
        });
        slots.truncate(last);
        let keeps = |(at, slot): (usize, Option<(usize, bool)>)| {
            slot.is_some_and(|(slot, by_value)| {
                !waiting[at + 1..].iter().flatten().any(|from| self.changes(*from, slot, by_value))
            })
        };
        slots.into_iter().enumerate().map(keeps).collect()
    }

    /// The slots an expression waits for, with those that their statements need.
    fn waiting_in(&self, e: &TExpr) -> Vec<usize> {
        let mut found: Vec<usize> = Vec::new();
        let mut code = vec![TStmt::Expr(e.clone())];
        for next in 0.. {
            exprs_mut(&mut code, &mut |e| {
                if let TExprKind::Move { slot } = e.kind {
                    if self.setups.contains_key(&slot) && !found.contains(&slot) {
                        found.push(slot);
                    }
                }
            });
            let Some(slot) = found.get(next) else { break };
            code = self.setups[slot].clone();
        }
        found
    }

    /// Can the statements behind `from` change the variable? A struct also
    /// changes through its fields and methods, so any use of it counts.
    fn changes(&self, from: usize, slot: usize, by_value: bool) -> bool {
        let setup = &self.setups[&from];
        let mut used = false;
        if by_value {
            exprs_mut(&mut setup.clone(), &mut |e| {
                used |= matches!(e.kind, TExprKind::LoadLocal(at) | TExprKind::Move { slot: at } if at == slot);
            });
        }
        used || stores_into(setup, slot)
    }

    fn lift_short_circuit(&mut self, op: BinOp, lhs: TExpr, rhs: &mut TExpr, out: &mut Vec<TStmt>) -> TExpr {
        let span = lhs.span;
        let slot = self.alloc_anon_slot("__both", Type::Bool);
        let both = expr(TExprKind::LoadLocal(slot), Type::Bool, span);
        out.push(TStmt::StoreLocal { slot, value: lhs, span });
        let mut then_body = Vec::new();
        self.lift_expr(rhs, &mut then_body);
        then_body.push(TStmt::StoreLocal { slot, value: take(rhs), span });
        let cond = if op == BinOp::And {
            both.clone()
        } else {
            expr(TExprKind::Unary { op: UnaryOp::Not, expr: Box::new(both.clone()) }, Type::Bool, span)
        };
        out.push(TStmt::If { cond, then_body, else_body: None, span });
        both
    }

    /// Does the expression still wait for statements?
    fn waits(&self, e: &mut TExpr) -> bool {
        let mut found = false;
        expr_mut(e, &mut |e| {
            found |= matches!(e.kind, TExprKind::Move { slot } if self.setups.contains_key(&slot));
        });
        found
    }

    fn save_operand(&mut self, e: &mut TExpr, out: &mut Vec<TStmt>) {
        let fixed = match &e.kind {
            TExprKind::IntLit(_)
            | TExprKind::FloatLit(_)
            | TExprKind::BoolLit(_)
            | TExprKind::StrLit(_)
            | TExprKind::NullLit
            | TExprKind::FuncRef { .. } => true,
            // Slots of the checker are written once.
            TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => self.slot_names[*slot].starts_with("__"),
            _ => e.ty == Type::Void,
        };
        if fixed {
            return;
        }
        let slot = self.alloc_anon_slot("__saved", e.ty.clone());
        let load = expr(TExprKind::LoadLocal(slot), e.ty.clone(), e.span);
        let span = e.span;
        out.push(TStmt::StoreLocal { slot, value: std::mem::replace(e, load), span });
    }

    /// Is the first argument a struct whose address the callee gets?
    fn passes_address(&self, e: &TExpr) -> bool {
        let TExprKind::Call { callee_key, args, .. } = &e.kind else { return false };
        let param = self.sigs.iter().flat_map(|sigs| sigs.values()).find(|sig| sig.key == *callee_key);
        args.first().is_some_and(|arg| arg.ty.is_value_struct())
            && param.is_some_and(|sig| matches!(sig.params.first(), Some((_, Type::Pointer(_)))))
    }

    /// Fixes which object is meant, but does not copy it.
    fn save_place(&mut self, e: &mut TExpr, out: &mut Vec<TStmt>) {
        match &mut e.kind {
            TExprKind::LoadLocal(_) => {}
            TExprKind::FieldLoad { base, .. } if base.ty.is_value_struct() => self.save_place(base, out),
            TExprKind::FieldLoad { base, .. } => self.save_operand(base, out),
            TExprKind::IndexLoad { base, index, .. } => {
                self.save_operand(base, out);
                self.save_operand(index, out);
            }
            _ => self.save_operand(e, out),
        }
    }
}

fn expr(kind: TExprKind, ty: Type, span: crate::diagnostics::Span) -> TExpr {
    TExpr { kind, ty, span }
}

fn take(e: &mut TExpr) -> TExpr {
    let empty = expr(TExprKind::BoolLit(false), Type::Bool, e.span);
    std::mem::replace(e, empty)
}
