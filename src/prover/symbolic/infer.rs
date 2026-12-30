//! Loop invariants that nobody wrote. Bounds and differences of the numbers a
//! loop changes are guessed from the state before it. The guesses that hold
//! there are assumed, the body is followed, and each guess that some way to the
//! next iteration breaks is dropped, until all that are left survive. So each
//! one is proven, by induction. This runs only where a check stayed unproven.
use crate::diagnostics::CompileError;
use crate::prover::linear::{Form, LinExpr};
use crate::prover::walk::{each_expr, each_stmt, own_exprs};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::BinOp;

use super::loops::Loop;
use super::{FnVerifier, SymState, SymVal};

/// Solver work for the guesses of one function, see `Solver::left`. After that
/// its other loops get none.
pub(in crate::prover) const WORK: usize = 400_000;
/// All functions share this if they only lack proofs of checks nobody wrote: a
/// build should not wait long to remove a few of those. After that each gets
/// `QUICK`.
pub(in crate::prover) const SPARE: usize = 1_000_000;
pub(in crate::prover) const QUICK: usize = 20_000;
/// Tries for one loop. Real ones settle in three.
const ROUNDS: usize = 8;
/// Variables that are related to each other, and values that bound them.
const RELATED: usize = 6;
const ANCHORS: usize = 12;

/// `sum(slots) + rest <= 0`, or `== 0`. What `rest` names never changes.
#[derive(Debug, Clone)]
pub(super) struct Guess {
    slots: Vec<(usize, i128)>,
    rest: LinExpr,
    equal: bool,
}

/// What is known about a loop whose body is being followed.
#[derive(Debug, Default)]
pub(super) struct Known {
    /// Holds on every way to the next iteration so far. Empty once proven.
    pub head: Vec<Guess>,
    /// Holds at every `break` so far.
    pub breaks: Vec<Guess>,
    /// The states at each `break`. A `test` of guesses needs none.
    pub ends: Vec<SymState>,
    pub test: bool,
}

/// How much inference this function may still do.
#[derive(Debug, Default)]
pub(super) struct Inference {
    pub work: usize,
    /// Inside of an attempt nothing is recorded, and checks count as passed.
    pub trying: usize,
    /// The attempts end when the solver has less work left than this.
    floor: usize,
}

impl Inference {
    pub(super) fn allowed(work: usize) -> Self {
        Self { work, trying: 0, floor: 0 }
    }
}

impl Guess {
    fn new(slots: &[(usize, i128)], rest: Option<LinExpr>, equal: bool) -> Option<Self> {
        Some(Self { slots: slots.to_vec(), rest: rest?, equal })
    }

    /// None if a variable has no number that can be named.
    fn form(&self, state: &SymState) -> Option<Form> {
        let mut sum = self.rest.clone();
        for &(slot, factor) in &self.slots {
            let Some(SymVal::Lin(now)) = state.env.get(&slot) else { return None };
            sum = sum.add_scaled(now, factor)?;
        }
        let zero = LinExpr::constant(0);
        Some(if self.equal { Form::eq(&sum, &zero) } else { Form::le(&sum, &zero) })
    }
}

impl<'a> FnVerifier<'a> {
    /// `before` is the state in front of the loop, `head` the one before any
    /// iteration.
    pub(super) fn infer(
        &mut self,
        this: &Loop<'a>,
        cond: Option<&'a TExpr>,
        before: &SymState,
        head: &SymState,
    ) -> Vec<Guess> {
        if self.inference.trying > 0 {
            // A loop in a loop shares what the outer one may use.
            return self.search(this, cond, before, head);
        }
        let start = self.solver.left();
        self.inference.floor = start.saturating_sub(self.inference.work);
        self.inference.trying += 1;
        let found = self.search(this, cond, before, head);
        self.inference.trying -= 1;
        self.inference.work = self.inference.work.saturating_sub(start - self.solver.left());
        found
    }

    fn is_tired(&self) -> bool {
        self.inference.work == 0 || self.solver.left() <= self.inference.floor
    }

    fn search(
        &mut self,
        this: &Loop<'a>,
        cond: Option<&'a TExpr>,
        before: &SymState,
        head: &SymState,
    ) -> Vec<Guess> {
        if self.is_tired() {
            return Vec::new();
        }
        let mut guesses = self.guesses(this, cond, before);
        self.keep_proven(&mut guesses, before);
        for _ in 0..ROUNDS {
            if guesses.is_empty() || self.is_tired() {
                break;
            }
            let count = guesses.len();
            let (loops, defers) = (self.loops.len(), self.defers.len());
            let result = self.follow(this, cond, guesses, true, &mut head.clone());
            self.loops.truncate(loops);
            self.known.truncate(loops);
            self.defers.truncate(defers);
            let Ok((_, known)) = result else { break };
            guesses = known.head;
            if guesses.len() == count && !self.is_tired() {
                return guesses;
            }
        }
        // The last set was not seen to survive.
        Vec::new()
    }

    pub(super) fn assume_guesses(&self, state: &mut SymState, guesses: &[Guess]) {
        for form in guesses.iter().filter_map(|guess| guess.form(state)).collect::<Vec<_>>() {
            state.assume(form);
        }
    }

    pub(super) fn keep_proven(&mut self, guesses: &mut Vec<Guess>, state: &SymState) {
        // Outside of an attempt this only looks which proven facts still hold.
        guesses.retain(|guess| {
            let stop = self.inference.trying > 0 && self.is_tired();
            !stop && guess.form(state).is_some_and(|form| self.proven(state, &form))
        });
    }

    fn guesses(&mut self, this: &Loop<'a>, cond: Option<&'a TExpr>, before: &SymState) -> Vec<Guess> {
        let mut slots: Vec<usize> = Vec::new();
        // Other numbers of the loop, which may be limits.
        let mut read: Vec<usize> = Vec::new();
        let mut limits: Vec<&TExpr> = Vec::new();
        let mut anchors = vec![LinExpr::constant(0)];
        let mut look = |e: &'a TExpr| {
            each_expr(e, &mut |e| match &e.kind {
                TExprKind::LoadLocal(slot) if !read.contains(slot) => read.push(*slot),
                TExprKind::Binary { op: BinOp::Mod, rhs, .. } => limits.push(rhs),
                TExprKind::Binary { op: BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte, lhs, rhs, .. } => {
                    limits.extend([&**lhs, &**rhs]);
                }
                _ => {}
            });
        };
        cond.into_iter().for_each(&mut look);
        for part in [this.body, this.step.map_or(&[], std::slice::from_ref)] {
            each_stmt(part, &mut |stmt| {
                if let TStmt::StoreLocal { slot, .. } = stmt {
                    if !slots.contains(slot) {
                        slots.push(*slot);
                    }
                }
                own_exprs(stmt, &mut look);
            });
        }
        let first = |slot: &usize| match before.env.get(slot) {
            Some(SymVal::Lin(first)) => Some((*slot, first.clone())),
            _ => None,
        };
        let numbers: Vec<(usize, LinExpr)> = slots.iter().filter_map(first).collect();
        let mut anchor = |value: LinExpr| {
            if anchors.len() < ANCHORS && !anchors.contains(&value) {
                anchors.push(value);
            }
        };
        numbers.iter().for_each(|(_, first)| anchor(first.clone()));
        for limit in limits {
            // The value before the loop. It bounds nothing if it changes.
            let mut state = before.clone();
            let outer = std::mem::replace(&mut self.in_contract, true);
            let value = if is_plain(limit) { self.eval(limit, &mut state) } else { Ok(SymVal::Opaque) };
            self.in_contract = outer;
            if let Ok(SymVal::Lin(value)) = value {
                anchor(value);
            }
        }
        for slot in read.iter().filter(|slot| !slots.contains(slot)) {
            if let Some(SymVal::Lin(value) | SymVal::Slice(value)) = before.env.get(slot) {
                anchor(value.clone());
            }
        }

        let mut all = Vec::new();
        for (slot, _) in &numbers {
            for anchor in &anchors {
                let below = anchor.scale(-1);
                all.push(Guess::new(&[(*slot, 1)], below.as_ref().and_then(|e| e.offset(1)), false));
                all.push(Guess::new(&[(*slot, 1)], below, false));
                all.push(Guess::new(&[(*slot, -1)], Some(anchor.clone()), false));
                all.push(Guess::new(&[(*slot, -1)], anchor.offset(-1), false));
            }
        }
        let related = &numbers[..numbers.len().min(RELATED)];
        for (i, (a, first_a)) in related.iter().enumerate() {
            for (j, (b, first_b)) in related.iter().enumerate().filter(|(j, _)| *j != i) {
                let pair = [(*a, 1), (*b, -1)];
                for gap in [1, 0, -1] {
                    all.push(Guess::new(&pair, Some(LinExpr::constant(gap)), false));
                }
                // One never gains on the other, or they move together or apart.
                all.push(Guess::new(&pair, first_b.sub(first_a), false));
                if i < j {
                    all.push(Guess::new(&pair, first_b.sub(first_a), true));
                    all.push(Guess::new(&[(*a, 1), (*b, 1)], first_a.add(first_b).and_then(|e| e.scale(-1)), true));
                }
                for (c, first_c) in related.iter().skip(j + 1).filter(|(c, _)| c != a) {
                    let rest = first_b.add(first_c).and_then(|e| e.sub(first_a));
                    all.push(Guess::new(&[(*a, 1), (*b, -1), (*c, -1)], rest, true));
                }
            }
        }
        all.into_iter().flatten().collect()
    }

    /// Follows one iteration. Returns the state after a false condition and
    /// what is left of the guesses. `test` looks which ones the body keeps.
    pub(super) fn follow(
        &mut self,
        this: &Loop<'a>,
        cond: Option<&'a TExpr>,
        guesses: Vec<Guess>,
        test: bool,
        head: &mut SymState,
    ) -> Result<(SymState, Known), CompileError> {
        self.assume_guesses(head, &guesses);
        // Evaluate the condition once, then split its post-state: it may write.
        let guard = match cond {
            Some(cond) => self.eval(cond, head)?.form(),
            None => Form::True,
        };
        let mut iteration = head.clone();
        iteration.assume(guard.clone());
        iteration.terminated = self.unreachable(&iteration);
        let mut exit = head.clone();
        exit.assume(guard.negate());
        exit.terminated = self.unreachable(&exit);

        self.loops.push(*this);
        self.known.push(Known { head: if test { guesses.clone() } else { Vec::new() }, breaks: guesses, ends: Vec::new(), test });
        let followed = self.verify_block(this.body, &mut iteration);
        self.loops.pop();
        followed?;
        if !iteration.terminated {
            self.next_iteration(this, &mut iteration)?;
        }
        Ok((exit, self.known.pop().unwrap_or_default()))
    }
}

/// Names, fields, lengths and arithmetic: evaluating it changes nothing.
fn is_plain(e: &TExpr) -> bool {
    let mut plain = true;
    each_expr(e, &mut |e| {
        plain &= matches!(
            e.kind,
            TExprKind::IntLit(_) | TExprKind::LoadLocal(_) | TExprKind::Binary { .. } | TExprKind::Unary { .. }
                | TExprKind::Cast { .. } | TExprKind::FieldLoad { .. } | TExprKind::SliceLen { .. }
                | TExprKind::StrLen { .. }
        );
    });
    plain
}
