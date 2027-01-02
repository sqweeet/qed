//! Loops. The body is analyzed until the state at its start stops changing,
//! so the second iteration is checked as strictly as the first.

use std::collections::BTreeSet;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TContract, TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::build::{not, when};
use super::super::spot::Spot;
use super::super::state::State;
use super::Analyzer;

/// States at the `break` and `continue` statements of a loop.
#[derive(Default)]
pub(super) struct LoopExits {
    pub breaks: Vec<State>,
    continues: Vec<State>,
    /// `Val::id` of the element that `for x in v` visits, or zero.
    pub element: u32,
    /// Plain fields of inner objects that the body stored borrows in.
    pub stores: BTreeSet<Spot>,
    /// The same for borrows that ended there.
    pub ended: BTreeSet<Spot>,
}

/// The parts of a loop; `step` is empty for `while`.
struct Parts<'a> {
    cond: Option<&'a TExpr>,
    step: Option<&'a TStmt>,
    body: &'a [TStmt],
}

struct Lowered {
    setup: Vec<TStmt>,
    cond: Option<TExpr>,
    body: Vec<TStmt>,
    step: Vec<TStmt>,
}

impl<'a> Analyzer<'a> {
    pub(super) fn loop_statement(&mut self, stmt: &'a TStmt, out: &mut Vec<TStmt>) -> Result<(), CompileError> {
        let key = stmt as *const TStmt as usize;
        match stmt {
            TStmt::While { cond, invariants, body, span } => {
                let parts = Parts { cond: Some(cond), step: None, body };
                self.check_invariants(invariants)?;
                let done = self.repeat(key, &parts)?;
                let (cond, body) = join_condition(done.setup, done.cond, done.body);
                out.push(TStmt::While {
                    cond: cond.unwrap_or_else(|| truth(*span)),
                    invariants: invariants.clone(),
                    body,
                    span: *span,
                });
            }
            TStmt::For { init, cond, step, invariants, body, span, iter_source } => {
                self.open_scope(false);
                let mut setup = Vec::new();
                if let Some(init) = init {
                    self.statement(init, &mut setup)?;
                }
                let parts = Parts { cond: cond.as_ref(), step: step.as_deref(), body };
                self.check_invariants(invariants)?;
                let done = self.repeat(key, &parts)?;
                let init = if setup.len() == 1 { setup.pop() } else { None };
                let (cond, body) = join_condition(done.setup, done.cond, done.body);
                setup.push(TStmt::For {
                    init: init.map(Box::new),
                    cond,
                    step: single(done.step).map(Box::new),
                    invariants: invariants.clone(),
                    body,
                    span: *span,
                    iter_source: *iter_source,
                });
                self.close_scope(&mut setup)?;
                if setup.len() == 1 {
                    out.append(&mut setup);
                } else {
                    out.push(TStmt::Block(setup));
                }
            }
            _ => unreachable!("called for a loop"),
        }
        Ok(())
    }

    fn check_invariants(&mut self, invariants: &[TContract]) -> Result<(), CompileError> {
        for invariant in invariants.iter().filter(|i| i.runtime_check) {
            self.check_reads(&invariant.expr)?;
        }
        Ok(())
    }

    fn repeat(&mut self, key: usize, parts: &Parts<'a>) -> Result<Lowered, CompileError> {
        let slots = self.slots.types.len();
        let mut head = self.state.clone();
        if let Some(known) = self.loop_heads.get(&key) {
            // An outer loop runs this one again: start from the known answer.
            head.join(&known.clone(), &mut Vec::new());
        }
        loop {
            self.slots.truncate(slots);
            self.state = head.clone();
            self.state.truncate(slots);
            let (done, mut back, after) = self.iteration(parts)?;
            back.forget_objects(&head);
            let mut next = head.clone();
            next.join(&back, &mut self.wanted.partly_owned);
            if next == head {
                self.state = after;
                let mut known = head;
                known.forget_roots_from(self.func.slot_types.len());
                known.truncate(self.func.slot_types.len());
                self.loop_heads.insert(key, known);
                return Ok(done);
            }
            head = next;
        }
    }

    /// One iteration. Returns the code, the state for the next iteration, and
    /// the state after the loop.
    fn iteration(&mut self, parts: &Parts<'a>) -> Result<(Lowered, State, State), CompileError> {
        self.loops.push(LoopExits::default());
        self.open_scope(true);
        let mut setup = Vec::new();
        let cond = match parts.cond {
            Some(cond) => Some(self.condition(cond, &mut setup)?),
            None => None,
        };
        let mut after = self.state.clone();
        if let Some(cond) = parts.cond {
            after.empty.extend(self.null_fields(cond, false));
            after.learn_nulls(self.nulls_if(cond, false));
            after.learn_null_slots(&self.null_slots(cond, false));
            let runs = (self.nulls_if(cond, true), self.null_slots(cond, true));
            self.state.learn_nulls(runs.0);
            self.state.learn_null_slots(&runs.1);
        }
        if cond.as_ref().is_none_or(|c| matches!(c.kind, TExprKind::BoolLit(true))) {
            after.live = false;
        }
        let mut body = Vec::new();
        self.open_scope(false);
        let (first, rest) = parts.body.split_at(self.visits(parts.body).map_or(0, |_| 1));
        self.statements(first, &mut body)?;
        if let Some(visit) = self.visits(first) {
            self.loops.last_mut().expect("this loop").element = self.state.slot(visit.element).id;
        }
        self.statements(rest, &mut body)?;
        self.close_scope(&mut body)?;
        self.close_scope(&mut body)?;

        let exits = self.loops.pop().expect("the loop");
        for state in &exits.continues {
            self.join_state(state);
        }
        self.cleared = self.visits(first).map(|visit| self.cleared_by(&visit, &exits)).unwrap_or_default();
        for state in &exits.breaks {
            after.join(state, &mut self.wanted.partly_owned);
        }
        let mut step = Vec::new();
        if let Some(stmt) = parts.step {
            let live = self.state.live;
            // A step that never runs is still part of the loop.
            self.state.live = true;
            self.statement(stmt, &mut step)?;
            self.state.live = live;
        }
        let back = self.state.clone();
        Ok((Lowered { setup, cond, body, step }, back, after))
    }

    pub(super) fn loop_exit(&mut self, stmt: &TStmt, out: &mut Vec<TStmt>) -> Result<(), CompileError> {
        let depth = self.scopes.iter().rposition(|s| s.is_loop_body).expect("sema checks this");
        self.leave(depth, out)?;
        let mut state = self.state.clone();
        self.state.live = false;
        state.live = true;
        let exits = self.loops.last_mut().expect("a loop");
        if matches!(stmt, TStmt::Break) {
            exits.breaks.push(state);
        } else {
            exits.continues.push(state);
        }
        out.push(stmt.clone());
        Ok(())
    }
}

fn truth(span: Span) -> TExpr {
    TExpr { kind: TExprKind::BoolLit(true), ty: Type::Bool, span }
}

/// A condition with setup code moves into the body, so the setup runs before
/// every test. Other loops keep their shape.
fn join_condition(
    setup: Vec<TStmt>,
    cond: Option<TExpr>,
    body: Vec<TStmt>,
) -> (Option<TExpr>, Vec<TStmt>) {
    if setup.is_empty() {
        return (cond, body);
    }
    let mut whole = setup;
    if let Some(cond) = cond {
        whole.push(when(not(cond), vec![TStmt::Break], None));
    }
    whole.extend(body);
    (None, whole)
}

fn single(mut stmts: Vec<TStmt>) -> Option<TStmt> {
    match stmts.len() {
        0 => None,
        1 => stmts.pop(),
        _ => Some(TStmt::Block(stmts)),
    }
}
