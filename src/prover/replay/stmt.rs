//! Statements and calls.
use crate::prover::checks::Check;
use crate::sema::ir::{TContract, TExpr, TStmt};
use crate::diagnostics::Span;

use super::memory::Value;
use super::{Frame, Machine, Run, Stop};

/// How a statement ended.
#[derive(PartialEq, Eq)]
pub(super) enum Flow {
    Next,
    Break,
    Continue,
    Return,
}

impl<'a> Machine<'a> {
    fn fail<T>(&self, span: Span, check: Check) -> Run<T> {
        Err(Stop::Failed(self.frames.len(), span.start, span.end, check))
    }

    pub(super) fn require(&self, holds: bool, span: Span, check: Check) -> Run<()> {
        if holds { Ok(()) } else { self.fail(span, check) }
    }

    /// A contract in which something fails does not hold.
    pub(super) fn contract(&mut self, contract: &'a TContract) -> Run<bool> {
        let depth = self.frames.len();
        match self.test(&contract.expr) {
            Err(Stop::Failed(..)) => {
                self.frames.truncate(depth);
                Ok(false)
            }
            result => result,
        }
    }

    pub(super) fn frame(&mut self) -> &mut Frame<'a> {
        self.frames.last_mut().expect("a statement runs in a frame")
    }

    pub(super) fn burn(&mut self) -> Run<()> {
        self.left = self.left.checked_sub(1).ok_or(Stop::Unknown)?;
        Ok(())
    }

    /// The body of the function that was entered last. Its frame stays, with
    /// the result in the slot of the postconditions.
    pub(super) fn body(&mut self) -> Run<()> {
        let func = self.frame().func;
        self.block(&func.body).map(drop)
    }

    pub(super) fn call(&mut self, sym: &str, args: Vec<Value>, requires: &'a [TContract], span: Span) -> Run<Value> {
        let Some(func) = self.bodies.get(sym).copied() else { return Err(Stop::Unknown) };
        self.burn()?;
        let mut vals = Vec::with_capacity(args.len());
        for (arg, (_, _, ty)) in args.into_iter().zip(&func.params) {
            vals.push(self.copy(arg, ty)?);
        }
        self.enter(func, vals)?;
        for (i, req) in requires.iter().enumerate() {
            if !self.contract(req)? {
                self.frames.pop();
                return self.fail(span, Check::Requires(i));
            }
        }
        self.frame().slots.push(None);
        self.body()?;
        let result = self.frames.pop().and_then(|mut frame| frame.slots.pop().flatten());
        Ok(result.unwrap_or(Value::Unset))
    }

    fn block(&mut self, stmts: &'a [TStmt]) -> Run<Flow> {
        self.frame().defers.push(Vec::new());
        for stmt in stmts {
            let flow = self.stmt(stmt)?;
            if flow != Flow::Next {
                // A return has already run what was deferred: the result and
                // the postconditions depend on it.
                if flow != Flow::Return {
                    self.run_defers()?;
                }
                self.frame().defers.pop();
                return Ok(flow);
            }
        }
        self.run_defers()?;
        self.frame().defers.pop();
        Ok(Flow::Next)
    }

    /// What the innermost block has deferred, latest first.
    fn run_defers(&mut self) -> Run<()> {
        let pending = self.frame().defers.last().cloned().unwrap_or_default();
        pending.into_iter().rev().try_for_each(|stmt| self.stmt(stmt).map(drop))
    }

    fn stmt(&mut self, stmt: &'a TStmt) -> Run<Flow> {
        self.burn()?;
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                let value = self.eval(value)?;
                let func = self.frame().func;
                let ty = &func.slot_types[*slot];
                match self.frame().slots[*slot].clone() {
                    // Pointers into the storage of a struct stay valid.
                    Some(Value::Address(obj, offset)) if self.is_inline(ty) => self.store((obj, offset), ty, value)?,
                    _ => {
                        let value = self.copy(value, ty)?;
                        self.frame().slots[*slot] = Some(value);
                    }
                }
            }
            TStmt::StoreIndex { base, index, elem_ty, is_slice, value, span, .. } => {
                let base = self.eval(base)?;
                let index = self.int(index)?;
                let value = self.eval(value)?;
                let size = self.size(elem_ty);
                let place = match base {
                    Value::Slice(obj, len) if *is_slice => {
                        self.require((0..len).contains(&index), *span, Check::Store)?;
                        (obj, index as usize * size)
                    }
                    Value::Address(obj, start) => self.memory.element((obj, start), index, size)?,
                    _ => return Err(Stop::Unknown),
                };
                self.store(place, elem_ty, value)?;
            }
            TStmt::StoreField { base, offset, field_ty, value, .. } => {
                let base = self.eval(base)?;
                let value = self.eval(value)?;
                let Value::Address(obj, start) = base else { return Err(Stop::Unknown) };
                self.store((obj, start + offset), field_ty, value)?;
            }
            TStmt::Expr(expr) => drop(self.eval(expr)?),
            TStmt::Prove { cond, span, .. } => {
                let holds = self.test(cond)?;
                self.require(holds, *span, Check::Prove)?;
            }
            TStmt::Assert { cond, .. } => {
                if !self.test(cond)? {
                    return Err(Stop::Trapped);
                }
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                return if self.test(cond)? {
                    self.block(then_body)
                } else {
                    else_body.as_ref().map_or(Ok(Flow::Next), |body| self.block(body))
                };
            }
            TStmt::While { cond, invariants, body, span } => {
                return self.repeat(Some(cond), None, invariants, body, *span);
            }
            TStmt::For { init, cond, step, invariants, body, span, .. } => {
                if let Some(init) = init {
                    self.stmt(init)?;
                }
                return self.repeat(cond.as_ref(), step.as_deref(), invariants, body, *span);
            }
            TStmt::Return { value, span, .. } => return self.give_back(value.as_ref(), *span),
            TStmt::Break => return Ok(Flow::Break),
            TStmt::Continue => return Ok(Flow::Continue),
            TStmt::Defer { stmt, .. } => {
                if let Some(block) = self.frame().defers.last_mut() {
                    block.push(stmt);
                }
            }
            TStmt::Arena { body, .. } | TStmt::Block(body) => return self.block(body),
            TStmt::ArenaDestroy { .. } | TStmt::DropPtr { .. } | TStmt::DropSlice { .. } => {}
            TStmt::StateMachine { .. } => return Err(Stop::Unknown),
        }
        Ok(Flow::Next)
    }

    fn repeat(
        &mut self,
        cond: Option<&'a TExpr>,
        step: Option<&'a TStmt>,
        invariants: &'a [TContract],
        body: &'a [TStmt],
        span: Span,
    ) -> Run<Flow> {
        self.invariants(invariants, span, Check::Invariant)?;
        loop {
            if let Some(cond) = cond {
                if !self.test(cond)? {
                    return Ok(Flow::Next);
                }
            }
            self.burn()?;
            match self.block(body)? {
                Flow::Break => return Ok(Flow::Next),
                Flow::Return => return Ok(Flow::Return),
                Flow::Next | Flow::Continue => {}
            }
            if let Some(step) = step {
                self.stmt(step)?;
            }
            self.invariants(invariants, span, Check::Preserved)?;
        }
    }

    fn invariants(&mut self, invariants: &'a [TContract], span: Span, check: fn(usize) -> Check) -> Run<()> {
        for (i, inv) in invariants.iter().enumerate() {
            let holds = self.contract(inv)?;
            self.require(holds, span, check(i))?;
        }
        Ok(())
    }

    fn give_back(&mut self, value: Option<&'a TExpr>, span: Span) -> Run<Flow> {
        let func = self.frame().func;
        let mut result = None;
        if let Some(value) = value {
            let val = self.eval(value)?;
            result = Some(self.copy(val, &func.return_type)?);
        }
        for depth in (0..self.frame().defers.len()).rev() {
            for stmt in self.frame().defers[depth].clone().into_iter().rev() {
                self.stmt(stmt)?;
            }
        }
        if let Some(slot) = func.result_slot {
            self.frame().slots[slot] = result.clone();
        }
        for (i, ens) in func.ensures.iter().enumerate() {
            let holds = self.contract(ens)?;
            self.require(holds, span, Check::Ensures(i))?;
        }
        // A call has made room for the result after the locals.
        if let Some(place) = self.frame().slots.get_mut(func.slot_types.len()) {
            *place = result;
        }
        Ok(Flow::Return)
    }
}
