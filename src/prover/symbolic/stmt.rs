//! Verifies statements in execution order.
use crate::diagnostics::{CompileError, Span};
use crate::prover::checks::Check;
use crate::prover::solver::Origin;
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::obligation::Claim;
use super::{FnVerifier, SymState, SymVal};

impl<'a> FnVerifier<'a> {
    /// Verifies the statements of a block and what it deferred.
    pub(super) fn verify_block(
        &mut self,
        stmts: &'a [TStmt],
        state: &mut SymState,
    ) -> Result<(), CompileError> {
        self.defers.push(Vec::new());
        let mut result = Ok(());
        for stmt in stmts {
            if state.terminated || result.is_err() {
                break;
            }
            result = self.verify_stmt(stmt, state);
        }
        if result.is_ok() && !state.terminated {
            result = self.run_defers(self.defers.len() - 1, state);
        }
        self.defers.pop();
        result
    }

    /// Runs what the blocks from this depth on have deferred, latest first.
    pub(super) fn run_defers(&mut self, depth: usize, state: &mut SymState) -> Result<(), CompileError> {
        let pending: Vec<&'a TStmt> = self.defers[depth..].iter().flatten().rev().copied().collect();
        for stmt in pending {
            self.verify_stmt(stmt, state)?;
        }
        Ok(())
    }

    pub(super) fn verify_stmt(
        &mut self,
        stmt: &'a TStmt,
        state: &mut SymState,
    ) -> Result<(), CompileError> {
        self.note_facts(stmt, state);
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                let val = self.eval(value, state)?;
                self.store_local(state, *slot, val);
            }
            TStmt::StoreIndex { base, index, elem_ty, is_slice, value, span, .. } => {
                // `order_stores` has made sure that evaluating the index and the
                // value leaves the slice in place.
                let base = self.eval(base, state)?;
                let index = self.eval(index, state)?;
                let val = self.eval(value, state)?;
                self.access(state, &base, &index, elem_ty, *is_slice, (*span, Check::Store))?;
                self.expose(state, &val);
                let mut effects = Default::default();
                self.world.store_elem(elem_ty, &mut effects);
                self.forget(state, &effects, None);
            }
            TStmt::StoreField { base, value, offset, field_ty, span } => {
                let owner = self.eval(base, state)?;
                let val = self.eval(value, state)?;
                self.check_not_null(&owner, *span)?;
                self.watch_write(state, &base.ty, *offset, &val);
                if let SymVal::Obj(obj) = owner {
                    self.store_field(state, obj, *offset, field_ty, val);
                } else {
                    self.expose(state, &val);
                    let mut effects = Default::default();
                    self.world.store_field(&base.ty, *offset, field_ty, &mut effects);
                    self.forget(state, &effects, None);
                }
            }
            TStmt::Expr(expr) => {
                self.eval(expr, state)?;
            }
            TStmt::Assert { cond, span, .. } => {
                let form = self.eval(cond, state)?.form();
                self.note_assert(cond, *span, state, &form);
                state.assume(form);
                state.terminated |= self.unreachable(state);
            }
            TStmt::Prove { cond, raw_text, runtime_failure: Some(failure), span, .. } => {
                let goal = self.eval(cond, state)?.form();
                let site = (*span, Check::Prove);
                match matched_type(cond) {
                    None => self.oblige(state, goal, Claim::Range { text: raw_text, failure }, *span, site)?,
                    Some(ty) if self.world.enums.is_open(ty) => {
                        self.oblige(state, goal, Claim::Match { ty }, *span, site)?;
                    }
                    Some(_) => {
                        self.checks.visit(site.0, site.1, true);
                        state.assume(goal);
                    }
                }
            }
            TStmt::Prove { cond, raw_text, message, span, .. } => {
                let goal = self.eval(cond, state)?.form();
                let claim = Claim::Prove { text: raw_text, message: message.as_deref() };
                self.oblige(state, goal, claim, *span, (*span, Check::Prove))?;
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                let form = self.eval(cond, state)?.form();
                let mut then = self.branch(state, cond, &form, true);
                let mut other = self.branch(state, cond, &form, false);
                self.verify_block(then_body, &mut then)?;
                self.verify_block(else_body.as_deref().unwrap_or_default(), &mut other)?;
                self.join(state, &form, then, other);
            }
            TStmt::While { .. } | TStmt::For { .. } => self.verify_loop(stmt, state)?,
            TStmt::Return { value, span, .. } => self.verify_return(value.as_ref(), *span, state)?,
            TStmt::Continue => self.verify_continue(state)?,
            TStmt::Break => self.verify_break(state)?,
            TStmt::StateMachine { .. } => state.terminated = true,
            TStmt::Arena { body, .. } | TStmt::Block(body) => self.verify_block(body, state)?,
            TStmt::Defer { stmt, .. } => {
                if let Some(block) = self.defers.last_mut() {
                    block.push(stmt);
                }
            }
            TStmt::ArenaDestroy { .. } | TStmt::DropPtr { .. } | TStmt::DropSlice { .. } => {}
        }
        Ok(())
    }

    fn store_local(&mut self, state: &mut SymState, slot: usize, val: SymVal) {
        let ty = &self.func.slot_types[slot];
        let val = match (self.world.struct_id(ty), state.env.get(&slot)) {
            // The local keeps its storage, and pointers into it stay valid.
            (Some(_), Some(&SymVal::Obj(storage))) => return self.overwrite(state, storage, &val),
            (Some(id), _) => SymVal::Obj(self.copy_struct(state, &val, id)),
            _ => val,
        };
        let val = match val {
            SymVal::Opaque => self.fresh("__local".into(), ty, Origin::Lost),
            val => val,
        };
        state.env.insert(slot, val);
    }

    /// The result is evaluated before the deferred statements run, and the
    /// postconditions describe the state after them.
    fn verify_return(
        &mut self,
        value: Option<&'a TExpr>,
        span: Span,
        state: &mut SymState,
    ) -> Result<(), CompileError> {
        let result = match value {
            Some(value) => {
                let val = self.eval(value, state)?;
                Some(match self.world.struct_id(&value.ty) {
                    Some(id) => SymVal::Obj(self.copy_struct(state, &val, id)),
                    None => val,
                })
            }
            None => None,
        };
        self.run_defers(0, state)?;
        if let (Some(slot), Some(val)) = (self.func.result_slot, &result) {
            state.env.insert(slot, val.clone());
        }
        for (i, ens) in self.func.ensures.iter().enumerate() {
            let goal = self.contract(ens, state);
            let claim = Claim::Contract { code: "E0401", kind: "ensures", text: &ens.raw_text };
            self.oblige(state, goal, claim, span, (span, Check::Ensures(i)))?;
        }
        if let Some(exits) = &mut self.exits {
            exits.push((state.clone(), result));
        }
        state.terminated = true;
        Ok(())
    }
}

/// The enum in `value == A || value == B`, the last arm of a `match`. The other
/// check that the compiler adds is a chain of `&&` about a range.
fn matched_type(cond: &TExpr) -> Option<&Type> {
    match &cond.kind {
        TExprKind::Binary { op: BinOp::Or, lhs, .. } => matched_type(lhs),
        TExprKind::Binary { op: BinOp::Eq, lhs, .. } => Some(&lhs.ty),
        _ => None,
    }
}
