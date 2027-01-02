//! `return`: the value leaves, everything else is cleaned up.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TContract, TExpr, TStmt};
use crate::syntax::ast::Type;

use super::super::build::{not_null, store, when};
use super::super::summary::join_results;
use super::super::types::UNKNOWN;
use super::super::value::{Cause, Gone, Held, Loan, Owns, Pieces, Reach, Root, Val};
use super::super::walk::direct_local;
use super::scope::Exit;
use super::{Analyzer, Operand, Res};

pub(super) struct Returned {
    val: Val,
    /// Set if a parameter itself is returned.
    param: Option<usize>,
    /// The value borrows from a local. Allowed only if it is copied.
    error: Option<CompileError>,
    span: Span,
}

impl<'a> Analyzer<'a> {
    pub(super) fn return_value(
        &mut self,
        value: Option<&TExpr>,
        span: Span,
        ensures: &[TContract],
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        let mut result = match value {
            Some(value) => Some(self.returned(value, span, out)?),
            None => None,
        };
        let params = self.func.params.len();
        let mut cleanup = Vec::new();
        // Deferred code runs after the value is known and must leave it alone.
        let returned = self.returns.last().filter(|r| r.span == span).map(|r| Operand::new(r.val.clone(), None));
        self.pending.extend(returned.clone());
        self.run_exits(0, params, &mut cleanup)?;
        if returned.is_some() {
            let val = self.pending.pop().expect("the returned value").val;
            if let Some(dead) = &val.dead {
                return Err(self.dead_error("the returned value", dead, span));
            }
            self.note_use(&val);
        }
        self.note_exit();
        let mut params_cleanup = Vec::new();
        self.free_params(&mut params_cleanup);

        let mut checks = Vec::new();
        if !ensures.is_empty() {
            self.open_postconditions(value, &result, span);
            self.open_scope(false);
            for ens in ensures {
                let mut setup = Vec::new();
                let cond = self.operand(&ens.expr, &mut setup).map_err(|e| self.explain_entry(e))?.expr;
                checks.push((ens, cond, setup));
            }
        }
        let early = !params_cleanup.is_empty() || checks.iter().any(|(_, _, setup)| !setup.is_empty());
        if !cleanup.is_empty() || early {
            // The value may read memory that the cleanup frees.
            if let Some(value) = result.take() {
                let slot = match self.func.result_slot {
                    Some(slot) if !checks.is_empty() => slot,
                    _ => self.slots.add("__qed_ret_val", value.ty.clone()),
                };
                out.push(store(slot, value));
                result = Some(self.slots.load(slot, span));
            }
            out.append(&mut cleanup);
        }
        let mut runtime_ensures = Vec::new();
        for (ens, cond, setup) in checks {
            if !early {
                runtime_ensures.push(TContract { expr: cond, ..ens.clone() });
                continue;
            }
            out.extend(setup);
            out.push(TStmt::Prove {
                cond,
                raw_text: ens.raw_text.clone(),
                message: None,
                runtime_failure: Some(format!("postcondition '{}' failed", ens.raw_text)),
                relies_on: Vec::new(),
                span: ens.span,
                emit_runtime_check: true,
            });
        }
        if !ensures.is_empty() {
            self.close_scope(out)?;
        }
        out.append(&mut params_cleanup);
        out.push(TStmt::Return { value: result, span, runtime_ensures });
        self.state.live = false;
        Ok(())
    }

    /// A postcondition means the values that the caller passed, and the body may
    /// have released or moved a part of one.
    fn explain_entry(&self, mut error: CompileError) -> CompileError {
        for (name, ..) in &self.func.params {
            if error.message.starts_with(&format!("'{name}' points to freed memory")) {
                error.hint = Some(format!(
                    "in `ensures`, '{name}' is the value that the caller passed, and the body has released or moved a part of it; \
                     name only the numbers in it that you need, or keep '{name}' whole"
                ));
            }
        }
        error
    }

    /// Postconditions read the parameters and the result after the locals are
    /// gone. The result already belongs to the caller.
    fn open_postconditions(&mut self, source: Option<&TExpr>, value: &Option<TExpr>, span: Span) {
        for level in 0..self.scopes.len() {
            for exit in self.scopes[level].exits.clone() {
                match exit {
                    Exit::Leave(slot) if !self.func.params.iter().any(|p| p.1 == slot) => {
                        self.end_root(slot, Cause::LeftScope, Span::dummy());
                    }
                    _ => {}
                }
            }
        }
        let (Some(slot), Some(value)) = (self.func.result_slot, value) else { return };
        if !self.ctx.types.tracks(&value.ty) {
            return;
        }
        let loan = Loan::new(Root::Slot(slot), Reach::Whole, self.ctx.types.id(&value.ty), None);
        self.state.set(slot, Val::borrowed(vec![loan]));
        if let Some(local) = source.and_then(direct_local) {
            if self.state.slot(local).gone.is_some_and(|g| g.span == span) {
                self.state.set(local, Val::borrowed(vec![loan]));
            }
        }
    }

    fn returned(&mut self, value: &TExpr, span: Span, out: &mut Vec<TStmt>) -> Result<TExpr, CompileError> {
        let res = self.expr(value, out)?;
        self.check_alive(&res.val, span)?;
        if !self.ctx.types.tracks(&res.expr.ty) {
            return Ok(self.keep_temp(res, out).expr);
        }
        self.check_contents(&res.val, span)?;
        if res.val.is_owned() {
            return self.return_owned(res, span);
        }
        if let Some(slot) = direct_local(value) {
            let old = self.state.slot(slot);
            if old.owns == Owns::Yes || (old.owns == Owns::No && old.text) {
                let gone = Gone { freed: false, span, always: true };
                self.state.set(slot, Val { gone: Some(gone), ..Val::none() });
                return self.return_owned(Res { expr: res.expr, val: Val::clone(&old) }, span);
            }
            if old.owns == Owns::Maybe {
                return self.return_partly_owned(slot, res, span, out);
            }
        }
        if res.val.loans.iter().any(|l| self.is_arena(l.root)) {
            return Err(self.arena_return_error(span));
        }
        if self.plan.returns_owned_str && res.expr.ty == Type::Str {
            let expr = self.copy_string(res.expr);
            return self.return_owned(Res { expr, val: Val::owned() }, span);
        }
        // The caller cannot look behind the plain fields of a local.
        let mut res = res;
        let ty = self.ctx.types.id(&res.expr.ty);
        self.borrow_behind(&mut res.val, ty);
        if let Some(dead) = &res.val.dead {
            return Err(self.dead_error("the returned value", dead, span));
        }
        let local = res.val.tied().find(|l| matches!(l.root, Root::Slot(_)));
        let error = local.map(|l| self.return_local_error(l, span));
        let whole = |l: &Loan| l.reach == Reach::Whole;
        let param = direct_local(value)
            .and_then(|slot| self.func.params.iter().position(|p| p.1 == slot))
            .filter(|_| self.source_val(value, &res.val).single_loan().is_some_and(|l| whole(&l)));
        self.returns.push(Returned { val: res.val, param, error, span });
        Ok(res.expr)
    }

    fn return_owned(&mut self, res: Res, span: Span) -> Result<TExpr, CompileError> {
        let held = res.val.held.iter().filter_map(|h| h.loan.as_ref());
        if let Some(loan) = held.chain(res.val.tied()).find(|l| matches!(l.root, Root::Slot(_))) {
            return Err(self.return_local_error(loan, span));
        }
        self.return_pieces(&res.val);
        let val = Val { gone: None, dead: None, pieces: Pieces::new(), ..res.val };
        self.returns.push(Returned { val, param: None, error: None, span });
        Ok(res.expr)
    }

    /// Strings owned on some paths leave as owned on all of them.
    fn return_partly_owned(
        &mut self,
        slot: usize,
        res: Res,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<TExpr, CompileError> {
        let old = self.state.slot(slot);
        self.state.set(slot, Val::none());
        if res.expr.ty != Type::Str {
            if old.tied().next().is_some() {
                return Err(self.partly_owned_error(slot, &old, span));
            }
            let val = Val { owns: Owns::No, raw: true, loans: Vec::new(), ..Val::clone(&old) };
            self.returns.push(Returned { val, param: None, error: None, span });
            return Ok(res.expr);
        }
        let result = self.slots.add("__qed_result", Type::Str);
        let owner = self.hidden.get(&slot).copied().unwrap_or(slot);
        let owner = self.slots.load(owner, span);
        let copy = self.copy_string(res.expr);
        out.push(when(
            not_null(owner.clone()),
            vec![store(result, owner)],
            Some(vec![store(result, copy)]),
        ));
        self.return_owned(Res { expr: self.slots.load(result, span), val: Val::owned() }, span)
    }

    /// Decides who owns the result after all returns are known.
    pub(super) fn finish_returns(&mut self) -> Result<(), CompileError> {
        let returns = std::mem::take(&mut self.returns);
        let whole = returns.iter().find(|r| r.val.owns == Owns::Yes).map(|r| r.span);
        let owned = whole.or(returns.iter().find(|r| r.val.text).map(|r| r.span));
        let foreign = |r: &Returned| r.val.may_be_foreign() || r.error.is_some();
        if self.func.return_type == Type::Str && owned.is_some() && returns.iter().any(foreign) {
            self.wanted.returns_owned_str = true;
            return Ok(());
        }
        if let Some(new_at) = owned {
            // `return node` next to `return new Node`: the parameter goes to
            // the caller, so it has to be owned.
            // An enum that owns only its text may still hold borrowed pointers.
            let is_struct = self.ctx.types.is_owner(&self.func.return_type);
            let borrowed = |r: &&Returned| match whole {
                Some(_) if is_struct => r.val.may_be_foreign(),
                Some(_) => r.val.tied().next().is_some(),
                None => r.val.lent,
            };
            let tied = returns.iter().filter(|r| r.error.is_some() || borrowed(r));
            let mut consumed = Vec::new();
            for r in tied {
                match r.param {
                    Some(index) if r.error.is_none() => consumed.push(index),
                    _ => return Err(self.mixed_return_error(new_at, r.span)),
                }
            }
            if !consumed.is_empty() {
                consumed.into_iter().for_each(|index| self.wanted.consumed[index] = true);
                return Ok(());
            }
        }
        let mut result: Option<Val> = None;
        for r in returns {
            if let Some(error) = r.error {
                return Err(error);
            }
            result = Some(match result {
                Some(val) => join_results(&val, &r.val),
                None => r.val,
            });
        }
        let mut result = result.unwrap_or_else(Val::none);
        // Pointers read from plain fields of a local that is gone now.
        let known = result.loans.len();
        result.loans.retain(|l| matches!(l.root, Root::Param(_)));
        result.raw |= result.loans.len() < known;
        result.loans = result.loans.iter().map(|l| Loan { doubt: 0, ..*l }).collect();
        result.loans.dedup();
        let known = |h: &Held| h.is_own() || h.loan.is_none_or(|l| l.ty != UNKNOWN);
        let held = result.held.into_iter().filter(known).map(|h| Held { dead: None, ..h.without_ids() }).collect();
        self.summary.result = Val { held, gone: None, dead: None, cell: false, id: 0, ..result };
        Ok(())
    }
}
