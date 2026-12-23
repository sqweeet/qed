use std::collections::HashSet;

use crate::diagnostics::CompileError;
use crate::prover::linear::Form;
use crate::prover::report::ObligationStatus;
use crate::prover::solver::{is_path_unsat, prove_implication, ProveOutcome};
use crate::prover::VerifyMode;
use crate::sema::ir::TStmt;
use crate::syntax::ast::Type;

use super::{FnVerifier, SymState, SymVal};

impl<'a> FnVerifier<'a> {
    fn stmts_may_mutate_fields(&self, stmts: &[TStmt]) -> bool {
        stmts.iter().any(|s| self.stmt_may_mutate_fields(s))
    }

    fn stmt_may_mutate_fields(&self, stmt: &TStmt) -> bool {
        match stmt {
            TStmt::StoreField { .. } => true,
            TStmt::If { cond, then_body, else_body, .. } => {
                self.expr_may_mutate_fields(cond)
                    || self.stmts_may_mutate_fields(then_body)
                    || else_body
                        .as_deref()
                        .map(|b| self.stmts_may_mutate_fields(b))
                        .unwrap_or(false)
            }
            TStmt::While { cond, body, .. } => {
                self.expr_may_mutate_fields(cond) || self.stmts_may_mutate_fields(body)
            }
            TStmt::For { init, cond, step, body, .. } => {
                init.as_deref()
                    .map(|s| self.stmt_may_mutate_fields(s))
                    .unwrap_or(false)
                    || cond
                        .as_ref()
                        .map(|c| self.expr_may_mutate_fields(c))
                        .unwrap_or(false)
                    || step
                        .as_deref()
                        .map(|s| self.stmt_may_mutate_fields(s))
                        .unwrap_or(false)
                    || self.stmts_may_mutate_fields(body)
            }
            TStmt::Block(inner) | TStmt::Arena { body: inner, .. } => {
                self.stmts_may_mutate_fields(inner)
            }
            TStmt::Defer { stmt: inner, .. } => self.stmt_may_mutate_fields(inner),
            TStmt::StoreLocal { value, .. }
            | TStmt::Expr(value)
            | TStmt::Prove { cond: value, .. }
            | TStmt::Assert { cond: value, .. } => self.expr_may_mutate_fields(value),
            TStmt::StoreIndex { base, index, value, .. } => {
                self.expr_may_mutate_fields(base)
                    || self.expr_may_mutate_fields(index)
                    || self.expr_may_mutate_fields(value)
            }
            TStmt::Return { value: Some(v), .. } => self.expr_may_mutate_fields(v),
            TStmt::ArenaDestroy { .. } | TStmt::DropPtr { .. } | TStmt::DropSlice { .. } => true,
            _ => false,
        }
    }

    fn expr_may_mutate_fields(&self, expr: &crate::sema::ir::TExpr) -> bool {
        use crate::sema::ir::TExprKind;
        match &expr.kind {
            TExprKind::Call { callee_key, args, .. } => {
                if args.iter().any(|a| a.ty.is_data_enum_with(self.layouts) || self.expr_may_mutate_fields(a)) {
                    return true;
                }
                if let Some(summary) = self.summaries.get(callee_key) {
                    summary.changes_fields
                } else if let Some(callee) = self.registry.get(callee_key) {
                    callee.param_types.iter().any(|t| {
                        matches!(t, crate::syntax::ast::Type::Pointer(inner)
                            if matches!(inner.as_ref(), crate::syntax::ast::Type::Struct(_, _)))
                    })
                } else {
                    false
                }
            }
            TExprKind::Unary { expr: inner, .. }
            | TExprKind::Cast { expr: inner, .. }
            | TExprKind::BuiltinFree { ptr_expr: inner, .. }
            | TExprKind::SliceLen { slice: inner }
            | TExprKind::SlicePtr { slice: inner }
            | TExprKind::StrLen { expr: inner }
            | TExprKind::NewArray { len: inner, .. }
            | TExprKind::MakeSlice { len: inner, .. } => self.expr_may_mutate_fields(inner),
            TExprKind::Binary { lhs, rhs, .. } => {
                self.expr_may_mutate_fields(lhs) || self.expr_may_mutate_fields(rhs)
            }
            TExprKind::BuiltinPrint { args, .. } => {
                args.iter().any(|a| self.expr_may_mutate_fields(a))
            }
            TExprKind::IndexLoad { base, index, .. } => {
                self.expr_may_mutate_fields(base) || self.expr_may_mutate_fields(index)
            }
            TExprKind::FieldLoad { base, .. } => self.expr_may_mutate_fields(base),
            TExprKind::StrBuild { parts, .. } => {
                parts.iter().any(|p| self.expr_may_mutate_fields(p))
            }
            TExprKind::ArrayLit { elems, .. } => {
                elems.iter().any(|e| self.expr_may_mutate_fields(e))
            }
            TExprKind::NewStruct { field_inits, .. } => field_inits
                .iter()
                .any(|(_, _, e)| self.expr_may_mutate_fields(e)),
            _ => false,
        }
    }

    pub(super) fn verify_stmts(
        &mut self,
        stmts: &mut [TStmt],
        state: &mut SymState,
    ) -> Result<(), CompileError> {
        let mut previous = None;
        for stmt in stmts {
            if state.terminated {
                break;
            }
            self.verify_stmt(stmt, state, previous)?;
            previous = Some(&*stmt);
        }
        Ok(())
    }

    fn verify_stmt(
        &mut self,
        stmt: &mut TStmt,
        state: &mut SymState,
        previous: Option<&TStmt>,
    ) -> Result<(), CompileError> {
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                let mut sv = self.eval_expr(value, state)?;
                if matches!(sv, SymVal::Opaque) {
                    let slot_ty = self.slot_types.get(*slot).cloned().unwrap_or(Type::Void);
                    if matches!(
                        slot_ty,
                        Type::Int | Type::U8 | Type::Enum(_, _) | Type::Slice(_)
                    ) {
                        let name = self
                            .slot_names
                            .get(*slot)
                            .cloned()
                            .unwrap_or_else(|| format!("__slot_{}", slot));
                        sv = self.fresh_sym_for_type(name, &slot_ty, state);
                    }
                }
                state.set_null_info(*slot, &sv);
                state.env.insert(*slot, sv);
            }
            TStmt::StoreIndex {
                base,
                index,
                is_slice,
                check_bounds,
                value,
                span,
                ..
            } => {
                let bv = self.eval_expr(base, state)?;
                self.check_not_known_null(&bv, *span)?;
                let iv = self.eval_expr(index, state)?;
                if *is_slice {
                    self.verify_bounds_safety(&bv, &iv, state, *span, check_bounds)?;
                }
                self.eval_expr(value, state)?;
            }
            TStmt::StoreField {
                base,
                value,
                offset,
                span,
                ..
            } => {
                let bv = self.eval_expr(base, state)?;
                self.check_not_known_null(&bv, *span)?;
                let vv = self.eval_expr(value, state)?;
                if let SymVal::Obj(obj) = bv {
                    // A write through one pointer may affect every possible alias.
                    state.invalidate_alias_fields_except(obj, *offset);
                    state.fields.insert((obj, *offset), vv);
                } else {
                    // Store through an unknown/aliased pointer: every field fact becomes unknown.
                    state.invalidate_all_fields();
                }
            }
            TStmt::Expr(expr) => {
                self.eval_expr(expr, state)?;
            }
            TStmt::Assert { cond, .. } => {
                if let SymVal::Bool(f) = self.eval_expr(cond, state)? {
                    if matches!(f, Form::False) {
                        state.terminated = true;
                    } else {
                        state.assume(f);
                        if is_path_unsat(&state.path_conds) {
                            state.terminated = true;
                        }
                    }
                }
            }
            TStmt::Prove {
                cond,
                raw_text,
                message,
                span,
                emit_runtime_check,
                ..
            } => {
                let goal = match self.eval_expr(cond, state)? {
                    SymVal::Bool(f) => f,
                    _ => Form::Opaque,
                };
                match prove_implication(&state.path_conds, state.has_opaque_assumption, &goal) {
                    ProveOutcome::Proven => {
                        self.record("prove", raw_text, *span, ObligationStatus::Proven, None);
                        state.assume(goal);
                    }
                    ProveOutcome::Disproven(model) => {
                        let ce = self.format_model(&model);
                        self.record(
                            "prove",
                            raw_text,
                            *span,
                            ObligationStatus::Disproven,
                            Some(ce.clone()),
                        );
                        let extra = message
                            .as_ref()
                            .map(|m| format!(" ({})", m))
                            .unwrap_or_default();
                        return Err(CompileError::with_span(
                            "E0400",
                            &self.file,
                            &self.source,
                            *span,
                            format!("proof failed: '{}' is disproven{}", raw_text, extra),
                        )
                        .with_counterexample(ce)
                        .with_hint(
                            "strengthen preconditions ('requires'), add a branch check, or fix the logic",
                        ));
                    }
                    ProveOutcome::Unknown => {
                        if self.mode == VerifyMode::Strict {
                            return Err(CompileError::with_span(
                                "E0400",
                                &self.file,
                                &self.source,
                                *span,
                                format!(
                                    "proof obligation '{}' could not be proven statically",
                                    raw_text
                                ),
                            )
                            .with_hint(
                                "add linear 'requires'/'invariant' facts or use runtime 'assert(...)'",
                            ));
                        }
                        *emit_runtime_check = true;
                        self.record(
                            "prove",
                            raw_text,
                            *span,
                            ObligationStatus::RuntimeChecked,
                            None,
                        );
                        state.assume(goal);
                    }
                }
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                let cond_form = match self.eval_expr(cond, state)? {
                    SymVal::Bool(f) => f,
                    _ => Form::Opaque,
                };

                let mut then_state = state.clone();
                then_state.assume(cond_form.clone());
                apply_null_branch_facts(cond, true, &mut then_state);
                if !is_path_unsat(&then_state.path_conds) {
                    self.verify_stmts(then_body, &mut then_state)?;
                } else {
                    then_state.terminated = true;
                }

                let mut else_state = state.clone();
                else_state.assume(cond_form.negate());
                apply_null_branch_facts(cond, false, &mut else_state);
                if let Some(ebody) = else_body {
                    if !is_path_unsat(&else_state.path_conds) {
                        self.verify_stmts(ebody, &mut else_state)?;
                    } else {
                        else_state.terminated = true;
                    }
                }

                self.merge_branches(state, &cond_form, then_state, else_state);
            }
            TStmt::While { cond, invariants, body, .. } => {
                for inv in invariants.iter_mut() {
                    let goal = self.eval_bool_pure(&inv.expr, state);
                    self.check_obligation(
                        "invariant (entry)",
                        &inv.raw_text,
                        inv.span,
                        state,
                        &goal,
                        &mut inv.runtime_check,
                        "E0403",
                    )?;
                }

                let mut modified = HashSet::new();
                let counter = body.split_last().and_then(|(step, prefix)| {
                    collect_modified_slots(prefix, &mut modified);
                    let counter = super::induction::nonnegative_counter(
                        cond, step, &modified, previous, state,
                    );
                    collect_modified_slots_stmt(step, &mut modified);
                    counter
                });
                self.havoc_slots(state, &modified);
                // Loop bodies may mutate struct fields through calls/aliases.
                if self.stmts_may_mutate_fields(body) {
                    state.invalidate_all_fields();
                }

                let mut body_state = state.clone();
                if let Some(slot) = counter {
                    super::induction::assume_nonnegative(slot, &mut body_state);
                }
                for inv in invariants.iter() {
                    let f = self.eval_bool_pure(&inv.expr, &body_state);
                    body_state.assume(f);
                }
                if let SymVal::Bool(cf) = self.eval_expr(cond, &mut body_state)? {
                    body_state.assume(cf);
                }

                self.loop_stack.push((invariants.clone(), None));
                let body_res = self.verify_stmts(body, &mut body_state);
                self.loop_stack.pop();
                body_res?;
                if !body_state.terminated {
                    for inv in invariants.iter_mut() {
                        let goal = self.eval_bool_pure(&inv.expr, &body_state);
                        self.check_obligation(
                            "invariant (preserved)",
                            &inv.raw_text,
                            inv.span,
                            &body_state,
                            &goal,
                            &mut inv.runtime_check,
                            "E0403",
                        )?;
                    }
                }

                for inv in invariants.iter() {
                    let f = self.eval_bool_pure(&inv.expr, state);
                    state.assume(f);
                }
                let exit_cond = self.eval_bool_pure(cond, state);
                state.assume(exit_cond.negate());
            }
            TStmt::For { init, cond, step, invariants, body, .. } => {
                if let Some(init_stmt) = init {
                    self.verify_stmt(init_stmt, state, None)?;
                }
                for inv in invariants.iter_mut() {
                    let goal = self.eval_bool_pure(&inv.expr, state);
                    self.check_obligation(
                        "invariant (entry)",
                        &inv.raw_text,
                        inv.span,
                        state,
                        &goal,
                        &mut inv.runtime_check,
                        "E0403",
                    )?;
                }

                let mut modified = HashSet::new();
                collect_modified_slots(body, &mut modified);
                if let Some(step_stmt) = step {
                    collect_modified_slots_stmt(step_stmt, &mut modified);
                }
                self.havoc_slots(state, &modified);
                if self.stmts_may_mutate_fields(body)
                    || step
                        .as_deref()
                        .map(|s| self.stmt_may_mutate_fields(s))
                        .unwrap_or(false)
                {
                    state.invalidate_all_fields();
                }

                let mut body_state = state.clone();
                for inv in invariants.iter() {
                    let f = self.eval_bool_pure(&inv.expr, &body_state);
                    body_state.assume(f);
                }
                if let Some(c) = cond {
                    if let SymVal::Bool(cf) = self.eval_expr(c, &mut body_state)? {
                        body_state.assume(cf);
                    }
                }

                self.loop_stack
                    .push((invariants.clone(), step.as_deref().cloned()));
                let body_res = self.verify_stmts(body, &mut body_state);
                self.loop_stack.pop();
                body_res?;
                if !body_state.terminated {
                    if let Some(step_stmt) = step {
                        self.verify_stmt(step_stmt, &mut body_state, None)?;
                    }
                    for inv in invariants.iter_mut() {
                        let goal = self.eval_bool_pure(&inv.expr, &body_state);
                        self.check_obligation(
                            "invariant (preserved)",
                            &inv.raw_text,
                            inv.span,
                            &body_state,
                            &goal,
                            &mut inv.runtime_check,
                            "E0403",
                        )?;
                    }
                }

                for inv in invariants.iter() {
                    let f = self.eval_bool_pure(&inv.expr, state);
                    state.assume(f);
                }
                if let Some(c) = cond {
                    let exit_cond = self.eval_bool_pure(c, state);
                    state.assume(exit_cond.negate());
                }
            }
            TStmt::Return { value, span, runtime_ensures } => {
                let mut ret_state = state.clone();
                let mut ret_sv: Option<SymVal> = None;
                if let Some(val_expr) = value {
                    let sv = self.eval_expr(val_expr, &mut ret_state)?;
                    ret_sv = Some(sv.clone());
                    if let Some(res_slot) = self.result_slot {
                        ret_state.env.insert(res_slot, sv);
                    }
                }
                for ens in self.ensures.clone() {
                    let goal = self.eval_bool_pure(&ens.expr, &ret_state);
                    let mut needs_rt = false;
                    self.check_obligation(
                        "ensures",
                        &ens.raw_text,
                        *span,
                        &ret_state,
                        &goal,
                        &mut needs_rt,
                        "E0401",
                    )?;
                    if needs_rt {
                        let mut c = ens;
                        c.runtime_check = true;
                        runtime_ensures.push(c);
                    }
                }
                if self.summary_mode {
                    self.summary_exits.push((ret_state, ret_sv));
                }
                state.terminated = true;
            }
            TStmt::Continue => {
                // Soundness: verify loop invariant preservation on `continue;` back-edges!
                if let Some((invs, step_opt)) = self.loop_stack.last().cloned() {
                    let mut cont_state = state.clone();
                    if let Some(mut step_stmt) = step_opt {
                        self.verify_stmt(&mut step_stmt, &mut cont_state, None)?;
                    }
                    for inv in invs {
                        let goal = self.eval_bool_pure(&inv.expr, &cont_state);
                        let mut dummy_rt = false;
                        self.check_obligation(
                            "invariant (preserved)",
                            &inv.raw_text,
                            inv.span,
                            &cont_state,
                            &goal,
                            &mut dummy_rt,
                            "E0403",
                        )?;
                    }
                }
                state.terminated = true;
            }
            TStmt::Break | TStmt::StateMachine { .. } => state.terminated = true,
            TStmt::Arena { body, .. } | TStmt::Block(body) => self.verify_stmts(body, state)?,
            TStmt::Defer { stmt: inner, .. } => {
                let mut defer_state = state.clone();
                self.verify_stmt(inner, &mut defer_state, None)?;
            }
            TStmt::ArenaDestroy { .. } | TStmt::DropPtr { .. } | TStmt::DropSlice { .. } => {}
        }
        Ok(())
    }
}

fn collect_modified_slots(stmts: &[TStmt], out: &mut HashSet<usize>) {
    for s in stmts {
        collect_modified_slots_stmt(s, out);
    }
}

fn collect_modified_slots_stmt(stmt: &TStmt, out: &mut HashSet<usize>) {
    match stmt {
        TStmt::StoreLocal { slot, .. } => {
            out.insert(*slot);
        }
        TStmt::If { then_body, else_body, .. } => {
            collect_modified_slots(then_body, out);
            if let Some(eb) = else_body {
                collect_modified_slots(eb, out);
            }
        }
        TStmt::While { body, .. } => collect_modified_slots(body, out),
        TStmt::Defer { stmt, .. } => collect_modified_slots_stmt(stmt, out),
        TStmt::For { init, step, body, .. } => {
            if let Some(i) = init {
                collect_modified_slots_stmt(i, out);
            }
            if let Some(st) = step {
                collect_modified_slots_stmt(st, out);
            }
            collect_modified_slots(body, out);
        }
        TStmt::Block(stmts) | TStmt::Arena { body: stmts, .. } => collect_modified_slots(stmts, out),
        _ => {}
    }
}

pub(super) fn apply_null_branch_facts(
    cond: &crate::sema::ir::TExpr,
    is_then: bool,
    state: &mut SymState,
) {
    use crate::sema::ir::TExprKind;
    use crate::syntax::ast::BinOp;
    if let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind {
        let slot_opt = match (&lhs.kind, &rhs.kind) {
            (TExprKind::LoadLocal(s), TExprKind::NullLit)
            | (TExprKind::NullLit, TExprKind::LoadLocal(s)) => Some(*s),
            _ => None,
        };
        if let Some(s) = slot_opt {
            let is_null = match op {
                BinOp::Eq => is_then,
                BinOp::Neq => !is_then,
                _ => return,
            };
            if is_null {
                state.known_null.insert(s);
                state.non_null.remove(&s);
                state.env.insert(s, SymVal::Null);
            } else {
                state.non_null.insert(s);
                state.known_null.remove(&s);
                if matches!(state.env.get(&s), Some(SymVal::Null) | None) {
                    state.env.insert(s, SymVal::NonNull);
                }
            }
        }
    }
}
