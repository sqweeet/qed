//! Statement lowering.
use crate::sema::effects::has_effects;
use crate::sema::ir::{TContract, TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::pool;
use super::value::Val;
use super::CGen;

impl CGen<'_> {
    pub(super) fn stmts(&mut self, stmts: &[TStmt]) {
        for s in stmts {
            self.stmt(s);
        }
    }

    fn check(&mut self, cond: &TExpr, message: &str) {
        let c = self.expr(cond);
        self.violation_unless(&c.s, message);
    }

    fn invariants(&mut self, invariants: &[TContract]) {
        for inv in invariants.iter().filter(|i| i.runtime_check) {
            self.check(&inv.expr, &format!("loop invariant '{}' failed", inv.raw_text));
        }
    }

    fn ensures(&mut self, ensures: &[TContract]) {
        for e in ensures {
            self.check(&e.expr, &format!("postcondition '{}' failed", e.raw_text));
        }
    }

    fn store_local(&mut self, slot: usize, v: Val) {
        let name = self.slot_names[slot].clone();
        if v.s == name {
            return;
        }
        self.line(&format!("{name} = {};", v.s));
        if matches!(self.slot_types[slot], Type::Slice(_)) {
            // Keep the cached header in step with the variable.
            self.line(&match v.parts {
                Some((data, len)) => format!("{name}_p = {data}; {name}_n = {len};"),
                None => format!("{name}_p = {name} ? {name}->p : 0; {name}_n = {name} ? {name}->n : 0;"),
            });
        }
    }

    fn loop_body(&mut self, next: Option<String>, body: &[TStmt]) {
        self.loops.push(next);
        self.stmts(body);
        self.loops.pop();
    }

    fn if_else(&mut self, cond: &TExpr, then_body: &[TStmt], else_body: Option<&[TStmt]>) {
        let c = self.expr(cond);
        self.line(&format!("if ({}) {{", c.s));
        self.stmts(then_body);
        let mut open = 1;
        let mut rest = else_body;
        while let Some(body) = rest {
            let [TStmt::If { cond, then_body, else_body, span }] = body else {
                self.line("} else {");
                self.stmts(body);
                break;
            };
            // A long `else if` chain stays flat: clang limits block depth.
            let outer = std::mem::take(&mut self.out);
            self.mark(span.line);
            let marked = self.out.len();
            let c = self.expr(cond);
            let setup = std::mem::replace(&mut self.out, outer);
            let flat = setup.len() == marked;
            self.line(if flat { "} else" } else { "} else {" });
            self.out.push_str(&setup);
            self.line(&format!("if ({}) {{", c.s));
            open += usize::from(!flat);
            self.stmts(then_body);
            rest = else_body.as_deref();
        }
        for _ in 0..open {
            self.line("}");
        }
    }

    fn stmt(&mut self, s: &TStmt) {
        match s {
            TStmt::StoreLocal { slot, value, span } => {
                self.mark(span.line);
                let v = self.expr(value);
                self.store_local(*slot, v);
            }
            // The value runs first: it may replace the buffer or the length.
            TStmt::StoreIndex { base, index, elem_ty, is_slice, check_bounds, value, span } => {
                self.mark(span.line);
                let v = self.expr(value);
                let v = self.keep(v, &value.ty, has_effects(base) || has_effects(index));
                let mut place = self.seq(&[base, index]);
                let (i, b) = (place.pop().unwrap(), place.pop().unwrap());
                let place = self.index_place(b, &base.ty, i, elem_ty, *is_slice, *check_bounds);
                self.line(&format!("{place} = {};", v.s));
            }
            TStmt::StoreField { base, offset, field_ty, value, span } => {
                self.mark(span.line);
                let v = self.expr(value);
                let v = self.keep(v, &value.ty, has_effects(base));
                let object = self.object(base);
                let place = self.field(&object.s, *offset, field_ty);
                self.line(&format!("{place} = {};", v.s));
            }
            TStmt::Expr(e) => {
                self.mark(e.span.line);
                self.expr(e);
            }
            TStmt::Block(body) => {
                self.line("{");
                self.stmts(body);
                self.line("}");
            }
            TStmt::Prove { cond, raw_text, runtime_failure, emit_runtime_check, span, .. } => {
                if *emit_runtime_check {
                    self.mark(span.line);
                    match runtime_failure {
                        Some(message) => self.check(cond, message),
                        None => self.check(cond, &format!("prove({raw_text}) failed at runtime")),
                    }
                }
            }
            TStmt::Assert { cond, message, location, span } => {
                self.mark(span.line);
                let c = self.expr(cond);
                if location.is_empty() {
                    // `panic` has printed its message already.
                    self.line(&format!("if (!QLIKELY({})) qed_die(0);", c.s));
                } else {
                    self.trap_unless(&c.s, &format!("ASSERTION FAILED ({location}): {message}"));
                }
            }
            TStmt::Return { value, runtime_ensures, span } => {
                self.mark(span.line);
                self.ret(value.as_ref(), runtime_ensures);
            }
            TStmt::If { cond, then_body, else_body, span } => {
                self.mark(span.line);
                self.if_else(cond, then_body, else_body.as_deref());
            }
            // Loops keep their exit test inside the body. C lets a compiler
            // assume that a loop with a condition ends; QED does not.
            TStmt::While { cond, invariants, body, span } => {
                self.mark(span.line);
                self.line("for (;;) {");
                self.invariants(invariants);
                let c = self.expr(cond);
                self.line(&format!("if (!{}) break;", c.s));
                self.loop_body(None, body);
                self.line("}");
            }
            TStmt::For { init, cond, step, invariants, body, span, .. } => {
                self.mark(span.line);
                if let Some(i) = init {
                    self.stmt(i);
                }
                // A `-g` build has no line to spare for the pragma.
                if self.debug.is_none() && step.as_deref().is_some_and(steps_by_variable) {
                    self.line("QED_NO_UNROLL");
                }
                self.line("for (;;) {");
                self.invariants(invariants);
                if let Some(c) = cond {
                    let c = self.expr(c);
                    self.line(&format!("if (!{}) break;", c.s));
                }
                let next = step.as_ref().map(|_| format!("next{}", self.id()));
                self.line("{");
                self.loop_body(next.clone(), body);
                self.line("}");
                if let (Some(next), Some(step)) = (next, step) {
                    self.line(&format!("{next}:;"));
                    self.stmt(step);
                }
                self.line("}");
            }
            TStmt::Break => self.line("break;"),
            TStmt::Continue => match self.loops.last().expect("continue outside loop").clone() {
                Some(label) => self.line(&format!("goto {label};")),
                None => self.line("continue;"),
            },
            TStmt::ArenaDestroy { arena_slot, .. } => {
                let name = &self.slot_names[*arena_slot];
                self.line(&format!("qed_arena_destroy({name}); {name} = 0;"));
            }
            TStmt::DropPtr { slot, .. } => {
                let name = &self.slot_names[*slot];
                let release = match self.pooled.size(&self.slot_types[*slot], self.layouts) {
                    Some(size) => pool::give(name, size),
                    None => format!("free({name});"),
                };
                self.line(&format!("{release} {name} = 0;"));
            }
            TStmt::DropSlice { slot, .. } => {
                let n = &self.slot_names[*slot];
                self.line(&format!("if ({n}) {{ free({n}_p); free({n}); {n} = 0; {n}_p = 0; {n}_n = 0; }}"));
            }
            TStmt::Defer { .. } | TStmt::Arena { .. } => unreachable!("lowered by the memory pass"),
            TStmt::StateMachine { .. } => unreachable!("--safe builds use the assembly backends"),
        }
    }

    fn ret(&mut self, value: Option<&TExpr>, runtime_ensures: &[TContract]) {
        let v = value.map(|e| self.expr(e));
        match (v, self.result_slot) {
            (Some(v), Some(slot)) if !runtime_ensures.is_empty() => {
                self.store_local(slot, v);
                self.ensures(runtime_ensures);
                self.line(&format!("return {};", self.slot_names[slot]));
            }
            (Some(v), _) => self.line(&format!("return {};", v.s)),
            (None, _) => {
                self.ensures(runtime_ensures);
                self.line("return;");
            }
        }
    }
}

/// Is it `i += k` with a `k` that is no constant? Unrolled, such a loop needs
/// `2 * k`, `3 * k` and so on in registers. That takes them from the loop
/// around it, and nothing in the body becomes simpler in return.
fn steps_by_variable(step: &TStmt) -> bool {
    let TStmt::StoreLocal { slot, value, .. } = step else { return false };
    let TExprKind::Binary { op: BinOp::Add, lhs, rhs, .. } = &value.kind else { return false };
    let is = |e: &TExpr, slot: usize| matches!(e.kind, TExprKind::LoadLocal(s) if s == slot);
    is(lhs, *slot) && !matches!(rhs.kind, TExprKind::IntLit(_))
}
