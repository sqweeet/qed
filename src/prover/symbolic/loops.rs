//! Loops: the invariants hold before the first iteration and after every
//! other one, so they are all that is known about the state in between.
use crate::diagnostics::{CompileError, Span};
use crate::prover::checks::Check;
use crate::prover::effects::Effects;
use crate::prover::hash::HashSet;
use crate::prover::linear::Form;
use crate::prover::solver::Origin;
use crate::sema::ir::{TContract, TExpr, TExprKind, TStmt};

use crate::prover::walk::{each_expr, each_stmt, own_exprs};

use super::claim::Claim;
use super::obligation::PRESERVED;
use super::{induction, FnVerifier, SymState, SymVal};

/// A loop whose body is being verified.
#[derive(Clone, Copy)]
pub(super) struct Loop<'a> {
    span: Span,
    invariants: &'a [TContract],
    pub(super) step: Option<&'a TStmt>,
    pub(super) body: &'a [TStmt],
    /// Blocks deeper than this belong to the body.
    depth: usize,
}

impl<'a> FnVerifier<'a> {
    pub(super) fn verify_loop(&mut self, stmt: &'a TStmt, state: &mut SymState) -> Result<(), CompileError> {
        let (cond, step, invariants, body, span) = match stmt {
            TStmt::While { cond, invariants, body, span } => (Some(cond), None, invariants, body, *span),
            TStmt::For { init, cond, step, invariants, body, span, .. } => {
                if let Some(init) = init {
                    self.verify_stmt(init, state)?;
                }
                (cond.as_ref(), step.as_deref(), invariants, body, *span)
            }
            _ => return Ok(()),
        };
        let this = Loop { span, invariants, step, body, depth: self.defers.len() };
        self.check_invariants(&this, "invariant (entry)", state)?;
        let before = (self.inference.work > 0).then(|| state.clone());

        let counter = cond.and_then(|cond| induction::counter(self, cond, body, step, state));
        self.forget_iterations(cond, body, step, state);
        state.skipped = true;
        let mut head = state.clone();
        if let Some(counter) = counter {
            counter.assume(&mut head);
        }
        self.assume_contracts(&mut head, invariants);
        let guesses = before.map_or(Vec::new(), |before| self.infer(&this, cond, &before, &head));
        let (exit, known) = self.follow(&this, cond, guesses, false, &mut head)?;
        if known.ends.is_empty() {
            *state = exit;
            return Ok(());
        }
        // A break bypasses both the back-edge and the false guard.
        let mut kept = known.breaks;
        self.keep_proven(&mut kept, &exit);
        let mut end = exit;
        drop_local(&mut end, state);
        for mut other in known.ends {
            drop_local(&mut other, state);
            let mut both = state.clone();
            self.join(&mut both, &Form::Opaque, end, other);
            end = both;
        }
        *state = end;
        self.assume_guesses(state, &kept);
        state.opaque = true;
        Ok(())
    }

    fn check_invariants(
        &mut self,
        this: &Loop<'a>,
        kind: &str,
        state: &mut SymState,
    ) -> Result<(), CompileError> {
        for (i, inv) in this.invariants.iter().enumerate() {
            let goal = self.contract(inv, state);
            let claim = Claim::Contract { code: "E0403", kind, text: &inv.raw_text };
            if inv.counter.is_some_and(|slot| !assigns(this.body, slot)) {
                // `for` runs only if start < end, starts there, and adds one
                // while the counter is below the end.
                self.given(state, goal, claim, inv.span, (this.span, Check::Invariant(i)));
                continue;
            }
            self.oblige_contract(state, inv, goal, claim, inv.span, (this.span, Check::Invariant(i)))?;
        }
        Ok(())
    }

    pub(super) fn next_iteration(&mut self, this: &Loop<'a>, state: &mut SymState) -> Result<(), CompileError> {
        if let Some(step) = this.step {
            self.verify_stmt(step, state)?;
        }
        self.check_invariants(this, PRESERVED, state)?;
        if let Some(mut guesses) = self.known.last_mut().map(|known| std::mem::take(&mut known.head)) {
            self.keep_proven(&mut guesses, state);
            self.known.last_mut().into_iter().for_each(|known| known.head = std::mem::take(&mut guesses));
        }
        Ok(())
    }

    pub(super) fn verify_continue(&mut self, state: &mut SymState) -> Result<(), CompileError> {
        if let Some(this) = self.loops.last().copied() {
            self.run_defers(this.depth, state)?;
            self.next_iteration(&this, state)?;
        }
        state.terminated = true;
        Ok(())
    }

    pub(super) fn verify_break(&mut self, state: &mut SymState) -> Result<(), CompileError> {
        if let Some(this) = self.loops.last().copied() {
            self.run_defers(this.depth, state)?;
        }
        if let Some(mut guesses) = self.known.last_mut().map(|known| std::mem::take(&mut known.breaks)) {
            self.keep_proven(&mut guesses, state);
            self.known.last_mut().into_iter().for_each(|known| {
                known.breaks = std::mem::take(&mut guesses);
                if !known.test {
                    known.ends.push(state.clone());
                }
            });
        }
        state.terminated = true;
        Ok(())
    }

    /// Turns the state before the loop into the state before any iteration.
    fn forget_iterations(
        &mut self,
        cond: Option<&TExpr>,
        body: &[TStmt],
        step: Option<&TStmt>,
        state: &mut SymState,
    ) {
        let mut effects = Effects::default();
        let mut assigned = HashSet::default();
        let mut used = HashSet::default();
        // Stores to an object that a local names.
        let mut direct = Vec::new();
        let mut uses = |e: &TExpr| {
            each_expr(e, &mut |e| {
                if let TExprKind::LoadLocal(slot) | TExprKind::Move { slot } = e.kind {
                    used.insert(slot);
                }
            });
        };
        if let Some(cond) = cond {
            self.world.expr_effects(cond, &mut effects);
            uses(cond);
        }
        for part in [body, step.map_or(&[], std::slice::from_ref)] {
            each_stmt(part, &mut |stmt| {
                own_exprs(stmt, &mut uses);
                match stmt {
                    TStmt::StoreLocal { slot, .. } => drop(assigned.insert(*slot)),
                    TStmt::StoreField { base, offset, field_ty, .. } => {
                        if let TExprKind::LoadLocal(slot) = base.kind {
                            direct.push((slot, &base.ty, *offset, field_ty));
                            own_exprs(stmt, &mut |e| self.world.expr_effects(e, &mut effects));
                            return;
                        }
                    }
                    _ => {}
                }
                self.world.stmt_effects(stmt, &mut effects);
            });
        }
        // An earlier iteration may have stored the address of anything it uses.
        for slot in used {
            if let Some(val) = state.env.get(&slot).cloned() {
                self.expose(state, &val);
            }
        }
        for (slot, base, offset, ty) in direct {
            match state.env.get(&slot) {
                Some(&SymVal::Obj(obj)) if !assigned.contains(&slot) => {
                    self.store_field(state, obj, offset, ty, SymVal::Opaque);
                }
                _ => self.world.store_field(base, offset, ty, &mut effects),
            }
        }

        self.forget(state, &effects, None);
        let mut assigned: Vec<usize> = assigned.into_iter().collect();
        assigned.sort_unstable();
        let func = self.func;
        for slot in assigned {
            if state.env.contains_key(&slot) {
                let (name, ty) = (&func.slot_names[slot], &func.slot_types[slot]);
                let any = self.havoc_value(name, ty, Origin::Loop);
                match (state.env.get(&slot), self.world.struct_id(ty)) {
                    (Some(&SymVal::Obj(storage)), Some(_)) => self.overwrite(state, storage, &any),
                    _ => drop(state.env.insert(slot, any)),
                }
            }
        }
    }
}

/// Forgets the conditions about values that nothing after the loop can name.
/// Each alternative costs the solver work or, past a limit, other facts.
fn drop_local(end: &mut SymState, outside: &SymState) {
    let mut named = HashSet::default();
    let slots = outside.env.keys().filter_map(|slot| end.env.get(slot));
    for val in slots.chain(end.fields.values()) {
        if let SymVal::Lin(e) | SymVal::Slice(e) | SymVal::Diff(e, _) | SymVal::Raw { bytes: e, .. } = val {
            named.extend(e.terms.iter().map(|(var, _)| *var));
        }
    }
    named.extend(end.text.values().chain(end.room.values()).flat_map(|e| &e.terms).map(|(var, _)| *var));
    named.extend(outside.path.iter().flat_map(|cond| cond.vars()).copied());
    let common = outside.path.len();
    let mut at = 0;
    end.path.retain(|cond| {
        at += 1;
        at <= common || cond.vars().is_empty() || cond.vars().iter().any(|var| named.contains(var))
    });
}

fn assigns(body: &[TStmt], target: usize) -> bool {
    let mut found = false;
    each_stmt(body, &mut |stmt| {
        found |= matches!(stmt, TStmt::StoreLocal { slot, .. } if *slot == target);
    });
    found
}
