//! Statements.

use crate::sema::ir::{TContract, TExpr, TExprKind, TStmt, TFunction};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::effects::{Effects, Out};
use super::fault::Fault;
use super::frame::State;
use super::heap::Heap;
use super::names::Name;
use super::value::{Ptr, Val};
use super::Pass;

/// The states with which a loop is left early.
struct Exits {
    breaks: State,
    continues: State,
    /// The number of scopes outside of its body.
    scopes: usize,
}

/// One call of a function.
pub(super) struct Frame<'a, 'p> {
    pub pass: &'p mut Pass<'a>,
    pub func: usize,
    pub code: &'a TFunction,
    pub state: State,
    pub effects: Effects,
    /// The object of the field that was read last.
    pub last_base: Option<Ptr>,
    /// The `defer` statements of every open scope.
    scopes: Vec<Vec<&'a TStmt>>,
    loops: Vec<Exits>,
    result: Val,
    exit: State,
}

/// A loop whose state does not settle loses the names of its objects.
const PATIENCE: usize = 12;

impl<'a> Frame<'a, '_> {
    /// Runs the function. None: it does not return.
    pub(super) fn run(pass: &mut Pass<'a>, func: usize, args: Vec<Val>, heap: Heap) -> Result<Option<Out>, Fault> {
        let code = pass.funcs[func];
        let qcnt = std::env::var("QCNT").is_ok().then(|| (std::time::Instant::now(), heap.cells.len(), heap.pairs.values().map(|p| p.len()).sum::<usize>()));
        let slots = code.params.iter().zip(args).map(|((_, slot, _), val)| (*slot, val)).collect();
        let state = State { live: true, slots, heap, ..State::default() };
        let mut frame = Frame {
            pass,
            func,
            code,
            state,
            effects: Effects::default(),
            last_base: None,
            scopes: Vec::new(),
            loops: Vec::new(),
            result: Val::default(),
            exit: State::default(),
        };
        frame.contracts(&code.requires)?;
        frame.block(&code.body)?;
        let end = std::mem::take(&mut frame.state);
        frame.exit.join(end);
        if let Some((t, c, p)) = qcnt { eprintln!("QCNT {} cells {} pairs {} us {}", code.key, c, p, t.elapsed().as_micros()); }
        for (index, (_, slot, _)) in code.params.iter().enumerate() {
            // Unless the variable has another value by now.
            let key = frame.pass.names.get(func, Name::Param(index, 0));
            let is_same = frame.exit.slots.get(slot).is_some_and(|val| val.ptr().key == key);
            if is_same && frame.pass.freed.contains(&(func, *slot)) {
                frame.exit.end_object(key);
                frame.exit.gone.insert(key);
            }
        }
        let Frame { exit, result, effects, .. } = frame;
        let State { live, heap, gone, left, .. } = exit;
        let left = left.into_iter().filter(|(key, _)| *key != 0).collect();
        Ok(live.then_some(Out { result, heap, effects, gone, left }))
    }

    fn contracts(&mut self, contracts: &'a [TContract]) -> Result<(), Fault> {
        contracts.iter().try_for_each(|contract| self.expr(&contract.expr).map(|_| ()))
    }

    /// Statements with a scope of their own.
    fn block(&mut self, stmts: &'a [TStmt]) -> Result<(), Fault> {
        self.scopes.push(Vec::new());
        self.stmts(stmts)?;
        if self.state.live {
            self.leave(self.scopes.len() - 1)?;
        }
        self.scopes.pop();
        Ok(())
    }

    /// Runs what the scopes from this one on have deferred.
    fn leave(&mut self, scope: usize) -> Result<(), Fault> {
        let deferred: Vec<&TStmt> = self.scopes[scope..].iter().rev().flat_map(|s| s.iter().rev().copied()).collect();
        deferred.into_iter().try_for_each(|stmt| self.stmt(stmt))
    }

    fn stmts(&mut self, stmts: &'a [TStmt]) -> Result<(), Fault> {
        for stmt in stmts {
            if !self.state.live {
                break;
            }
            self.stmt(stmt)?;
        }
        Ok(())
    }

    fn stmt(&mut self, stmt: &'a TStmt) -> Result<(), Fault> {
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                let val = self.expr(value)?;
                self.assign(*slot, val);
                self.state.steps.assign(*slot, grows(*slot, value));
            }
            TStmt::StoreField { base, offset, field_ty, value, .. } => {
                let spot = self.field_spot(base, *offset)?;
                let stored = self.write(spot, field_ty, value)?;
                let is_only = self.pass.types.pointee(&base.ty).is_some_and(|layout| {
                    layout.fields.iter().filter(|(_, ty, _)| self.pass.types.tracks(ty)).count() == 1
                });
                if let (Some((object, val)), true, false) = (stored, is_only, self.is_inline(field_ty)) {
                    self.state.note_whole(&object, &val.ptr());
                }
            }
            TStmt::StoreIndex { base, index, elem_ty, value, .. } => {
                let spot = self.element_spot(base, index)?;
                self.write(spot, elem_ty, value)?;
            }
            TStmt::Expr(expr) => {
                self.expr(expr)?;
            }
            TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => {
                self.expr(cond)?;
                self.refine(cond, true);
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                self.expr(cond)?;
                let before = self.state.clone();
                self.refine(cond, true);
                self.block(then_body)?;
                let then = std::mem::replace(&mut self.state, before);
                self.refine(cond, false);
                self.block(else_body.as_deref().unwrap_or_default())?;
                self.state.join(then);
            }
            TStmt::While { cond, body, .. } => self.repeat(Some(cond), None, body)?,
            TStmt::For { init, cond, step, body, .. } => {
                self.scopes.push(Vec::new());
                if let Some(init) = init {
                    self.stmt(init)?;
                }
                self.repeat(cond.as_ref(), step.as_deref(), body)?;
                self.scopes.pop();
            }
            TStmt::Return { value, runtime_ensures, .. } => {
                let val = match value {
                    Some(value) => self.expr(value)?,
                    None => Val::default(),
                };
                if let (Some(slot), false) = (self.code.result_slot, runtime_ensures.is_empty()) {
                    self.state.slots.insert(slot, val.clone());
                    self.contracts(runtime_ensures)?;
                    self.state.slots.remove(&slot);
                }
                self.state.pending.push(val);
                self.leave(0)?;
                let val = self.state.pending.pop().unwrap_or_default();
                if self.state.live {
                    if let (Some(value), Some(dead)) = (value, val.ptrs().find_map(|p| p.dead.clone().filter(|d| !d.null))) {
                        return Err(self.fault(dead, value));
                    }
                    self.result = self.result.join(&val);
                    let end = std::mem::take(&mut self.state);
                    self.exit.join(end);
                }
                self.state.live = false;
            }
            TStmt::Break | TStmt::Continue => {
                let Some(scopes) = self.loops.last().map(|exits| exits.scopes) else { return Ok(()) };
                self.leave(scopes)?;
                let state = std::mem::take(&mut self.state);
                let exits = self.loops.last_mut().expect("just looked at");
                match stmt {
                    TStmt::Break => exits.breaks.join(state),
                    _ => exits.continues.join(state),
                }
            }
            TStmt::Defer { stmt, .. } => {
                let scope = self.scopes.last_mut().expect("the body of a function is a scope");
                scope.push(stmt);
            }
            TStmt::Arena { body, .. } | TStmt::Block(body) => self.block(body)?,
            // The analyzer makes these later.
            TStmt::ArenaDestroy { .. } | TStmt::DropPtr { .. } | TStmt::DropSlice { .. } | TStmt::StateMachine { .. } => {}
        }
        Ok(())
    }

    /// `slot = val`: the variable gives its name to what it leads to.
    fn assign(&mut self, slot: usize, val: Val) {
        self.state.slots.remove(&slot);
        self.state.guards.assign(slot);
        self.state.pending.push(val);
        let parts = self.state.pending.last().map_or(0, |val| val.0.len());
        for index in 0..parts {
            let (at, ptr) = &self.state.pending.last().expect("just pushed").0[index];
            let (key, name) = (ptr.key, self.pass.names.get(self.func, Name::Slot(slot, *at)));
            self.state.forget(name);
            if key != 0 && key != name && self.outer(key) == 0 {
                self.state.rename(&|k| if k == key { name } else { k });
            }
        }
        let val = self.state.pending.pop().expect("just pushed");
        if val.ptrs().all(Ptr::is_null) {
            let name = self.pass.names.get(self.func, Name::Slot(slot, 0));
            self.state.forget(name);
            self.state.nobody(name);
        }
        self.state.slots.insert(slot, val);
    }

    fn repeat(&mut self, cond: Option<&'a TExpr>, step: Option<&'a TStmt>, body: &'a [TStmt]) -> Result<(), Fault> {
        for round in 0.. {
            if !self.state.live {
                break;
            }
            let head = self.state.clone();
            let exits = Exits { breaks: State::default(), continues: State::default(), scopes: self.scopes.len() };
            self.loops.push(exits);
            if let Some(cond) = cond {
                self.expr(cond)?;
            }
            let mut after = self.state.clone();
            if let Some(cond) = cond {
                self.refine(cond, true);
            }
            self.block(body)?;
            let exits = self.loops.pop().expect("just pushed");
            self.state.join(exits.continues);
            if let (Some(step), true) = (step, self.state.live) {
                self.stmt(step)?;
            }
            let mut next = head.clone();
            next.join(std::mem::take(&mut self.state));
            if round >= PATIENCE {
                next.rename(&|key| self.outer(key));
            }
            if next == head {
                after.live &= !cond.is_none_or(|cond| matches!(cond.kind, TExprKind::BoolLit(true)));
                self.state = after;
                if let (Some(cond), true) = (cond, self.state.live) {
                    self.refine(cond, false);
                }
                self.state.join(exits.breaks);
                break;
            }
            self.state = next;
        }
        Ok(())
    }

    /// What `cond` says about null.
    pub(super) fn refine(&mut self, cond: &TExpr, holds: bool) {
        match &cond.kind {
            TExprKind::Unary { op: UnaryOp::Not, expr } => self.refine(expr, !holds),
            TExprKind::Binary { op: BinOp::And, lhs, rhs, .. } if holds => {
                self.refine(lhs, true);
                self.refine(rhs, true);
            }
            TExprKind::Binary { op: BinOp::Or, lhs, rhs, .. } if !holds => {
                self.refine(lhs, false);
                self.refine(rhs, false);
            }
            TExprKind::Binary { op: op @ (BinOp::Eq | BinOp::Neq), lhs, rhs, .. } => {
                if let (TExprKind::LoadLocal(a), TExprKind::LoadLocal(b), Type::Pointer(_)) = (&lhs.kind, &rhs.kind, &lhs.ty) {
                    if (*op == BinOp::Eq) == holds {
                        self.is_same(*a, *b);
                    }
                    return;
                }
                let place = match (&lhs.kind, &rhs.kind) {
                    (place, TExprKind::NullLit) | (TExprKind::NullLit, place) => place,
                    _ => return,
                };
                match (place, (*op == BinOp::Eq) == holds) {
                    (TExprKind::LoadLocal(slot), true) => self.is_null(*slot),
                    // Not so for a string, where a literal is like null here.
                    (TExprKind::LoadLocal(slot), false) if matches!(self.code.slot_types[*slot], Type::Pointer(_)) => {
                        self.state.not_null(*slot);
                    }
                    (TExprKind::FieldLoad { base, offset, .. }, true) => {
                        if let TExprKind::LoadLocal(slot) = base.kind {
                            let object = self.state.slots.get(&slot).map_or(0, |val| val.ptr().key);
                            self.state.facts.note_empty(object, *offset);
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    /// Both variables lead to one object, or both are null.
    fn is_same(&mut self, a: usize, b: usize) {
        let [mine, theirs] = [a, b].map(|slot| self.state.slots.get(&slot).map(Val::ptr).unwrap_or_default());
        if mine.key == 0 || theirs.key == 0 || mine.key == theirs.key {
            return;
        }
        // The caller knows the name of a parameter.
        let (key, other) = if self.outer(mine.key) != 0 { (mine.key, theirs.key) } else { (theirs.key, mine.key) };
        if self.outer(other) != 0 {
            return;
        }
        self.state.rename(&|k| if k == other { key } else { k });
        for ptr in self.state.ptrs_mut().filter(|ptr| ptr.key == key) {
            ptr.above.extend(mine.above.iter().chain(&theirs.above).filter(|k| **k != other && **k != key));
            ptr.apart.extend(mine.apart.iter().chain(&theirs.apart).filter(|k| **k != other && **k != key));
            ptr.dead = ptr.dead.take().or_else(|| mine.dead.clone()).or_else(|| theirs.dead.clone());
        }
    }

    /// The variable is null here, so no object has its name.
    fn is_null(&mut self, slot: usize) {
        let key = self.state.slots.insert(slot, Val::default()).map_or(0, |val| val.ptr().key);
        if key != 0 {
            self.state.leave(&|place| place.key == key);
            self.state.nobody(key);
            if self.outer(key) != 0 {
                self.state.gone.insert(key);
            }
        }
    }
}

/// Is this `slot + 1`? The next number is a larger one: a loop that wraps around
/// would first run through every number of an array.
fn grows(slot: usize, value: &TExpr) -> bool {
    let TExprKind::Binary { op: BinOp::Add, lhs, rhs, .. } = &value.kind else { return false };
    matches!((&lhs.kind, &rhs.kind), (TExprKind::LoadLocal(from), TExprKind::IntLit(1..)) if *from == slot)
}
