use std::collections::{HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::prover::linear::{lin_eq_zero, lin_neq_zero, Form, LinExpr, LinIneq};
use crate::prover::report::ObligationStatus;
use crate::prover::solver::{is_path_unsat, prove_implication, ProveOutcome};
use crate::prover::VerifyMode;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::{FnVerifier, MachineInt, SymState, SymVal};

const I64_MAX: i128 = i64::MAX as i128;

fn lin_key(l: &LinExpr) -> String {
    format!("{:?}", l)
}

fn cast_byte(v: SymVal) -> SymVal {
    if let SymVal::Lin(l) = v {
        if let Some(c) = l.as_const() {
            return SymVal::Lin(LinExpr::constant(MachineInt::U8.wrap(c)));
        }
    }
    SymVal::Opaque
}

fn val_key(v: &SymVal) -> Option<String> {
    match v {
        SymVal::Lin(l) => Some(format!("L{}", lin_key(l))),
        SymVal::Diff(d, width) => Some(format!("D{width:?}{}", lin_key(d))),
        SymVal::Term(k) => Some(k.clone()),
        _ => None,
    }
}

fn op_key(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        _ => "?",
    }
}

impl<'a> FnVerifier<'a> {
    pub(super) fn eval_bool_pure(&mut self, expr: &TExpr, state: &SymState) -> Form {
        match self.eval_expr_pure(expr, state) {
            SymVal::Bool(f) => f,
            _ => Form::Opaque,
        }
    }

    fn proven_in(&self, state: &SymState, goal: &Form) -> bool {
        matches!(
            prove_implication(&state.path_conds, state.has_opaque_assumption, goal),
            ProveOutcome::Proven
        )
    }

    fn in_range(&self, e: &LinExpr, state: &SymState, width: MachineInt) -> bool {
        let (min, max) = width.bounds();
        let Some(hi) = e.sub(&LinExpr::constant(max)) else {
            return false;
        };
        let Some(lo) = LinExpr::constant(min).sub(e) else {
            return false;
        };
        self.proven_in(state, &Form::Le(LinIneq { expr: hi }))
            && self.proven_in(state, &Form::Le(LinIneq { expr: lo }))
    }

    fn int_neg(&self, v: SymVal, state: &SymState) -> SymVal {
        match v {
            SymVal::Lin(l) => {
                let key = val_key(&SymVal::Lin(l.clone()));
                if let Some(c) = l.as_const() {
                    return SymVal::Lin(LinExpr::constant(MachineInt::I64.wrap(-c)));
                }
                if let Some(neg) = l.scale(-1) {
                    if self.in_range(&neg, state, MachineInt::I64) {
                        return SymVal::Lin(neg);
                    }
                }
                key.map(|k| SymVal::Term(format!("(neg{})", k)))
                    .unwrap_or(SymVal::Opaque)
            }
            SymVal::Diff(d, width) => SymVal::Term(format!("(negD{width:?}{})", lin_key(&d))),
            SymVal::Term(k) => SymVal::Term(format!("(neg{})", k)),
            _ => SymVal::Opaque,
        }
    }

    fn int_arith(
        &self,
        ty: &Type,
        op: BinOp,
        lv: SymVal,
        rv: SymVal,
        state: &SymState,
    ) -> SymVal {
        let width = if *ty == Type::U8 { MachineInt::U8 } else { MachineInt::I64 };
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                if let (SymVal::Lin(a), SymVal::Lin(b)) = (&lv, &rv) {
                    if let (Some(ca), Some(cb)) = (a.as_const(), b.as_const()) {
                        let c = match op {
                            BinOp::Add => ca.wrapping_add(cb),
                            BinOp::Sub => ca.wrapping_sub(cb),
                            BinOp::Mul => ca.wrapping_mul(cb),
                            _ => unreachable!(),
                        };
                        return SymVal::Lin(LinExpr::constant(width.wrap(c)));
                    }
                    let cand = match op {
                        BinOp::Add => a.add(b),
                        BinOp::Sub => a.sub(b),
                        BinOp::Mul => {
                            if let Some(c) = a.as_const() {
                                b.scale(c)
                            } else if let Some(c) = b.as_const() {
                                a.scale(c)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(e) = cand {
                        if self.in_range(&e, state, width) {
                            return SymVal::Lin(e);
                        }
                        if op == BinOp::Sub {
                            return SymVal::Diff(e, width);
                        }
                    }
                }
                if let (Some(ka), Some(kb)) = (val_key(&lv), val_key(&rv)) {
                    let (ka, kb) = if matches!(op, BinOp::Add | BinOp::Mul) && ka > kb {
                        (kb, ka)
                    } else {
                        (ka, kb)
                    };
                    return SymVal::Term(format!("({width:?}:{}{}{})", ka, op_key(op), kb));
                }
                SymVal::Opaque
            }
            BinOp::Div | BinOp::Mod => {
                if let (SymVal::Lin(a), SymVal::Lin(b)) = (&lv, &rv) {
                    if let (Some(ca), Some(cb)) = (a.as_const(), b.as_const()) {
                        if cb != 0 {
                            let c = if op == BinOp::Div {
                                ca / cb
                            } else {
                                ca % cb
                            };
                            return SymVal::Lin(LinExpr::constant(width.wrap(c)));
                        }
                    }
                }
                if let (Some(ka), Some(kb)) = (val_key(&lv), val_key(&rv)) {
                    return SymVal::Term(format!("({width:?}:{}{}{})", ka, op_key(op), kb));
                }
                SymVal::Opaque
            }
            _ => SymVal::Opaque,
        }
    }

    pub(super) fn eval_expr_pure(&mut self, expr: &TExpr, state: &SymState) -> SymVal {
        match &expr.kind {
            TExprKind::IntLit(v) => SymVal::Lin(LinExpr::constant(*v as i128)),
            TExprKind::BoolLit(true) => SymVal::Bool(Form::True),
            TExprKind::BoolLit(false) => SymVal::Bool(Form::False),
            TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => {
                state.env.get(slot).cloned().unwrap_or(SymVal::Opaque)
            }
            TExprKind::SliceLen { slice } => match self.eval_expr_pure(slice, state) {
                SymVal::Slice(len_expr) => SymVal::Lin(len_expr),
                _ => SymVal::Opaque,
            },
            TExprKind::FieldLoad { base, offset, .. } => match self.eval_expr_pure(base, state) {
                SymVal::Obj(obj) => state
                    .fields
                    .get(&(obj, *offset))
                    .cloned()
                    .unwrap_or(SymVal::Opaque),
                _ => SymVal::Opaque,
            },
            TExprKind::Unary { op, expr: inner } => {
                let v = self.eval_expr_pure(inner, state);
                match op {
                    UnaryOp::Neg => {
                        if expr.ty == Type::Int {
                            self.int_neg(v, state)
                        } else {
                            match v {
                                SymVal::Lin(l) => l
                                    .scale(-1)
                                    .map(SymVal::Lin)
                                    .unwrap_or(SymVal::Opaque),
                                _ => SymVal::Opaque,
                            }
                        }
                    }
                    UnaryOp::Not => match v {
                        SymVal::Bool(f) => SymVal::Bool(f.negate()),
                        _ => SymVal::Opaque,
                    },
                    _ => SymVal::Opaque,
                }
            }
            TExprKind::Cast { expr: inner, from_ty, .. } if expr.ty == Type::U8 && from_ty.is_integer() => {
                cast_byte(self.eval_expr_pure(inner, state))
            }
            TExprKind::FuncRef { .. } => SymVal::Opaque,
            TExprKind::CallIndirect { args, .. } => {
                for a in args {
                    let _ = self.eval_expr_pure(a, state);
                }
                SymVal::Opaque
            }
            TExprKind::Binary { op, lhs, rhs, .. } => {
                let lv = self.eval_expr_pure(lhs, state);
                if let SymVal::Bool(f) = &lv {
                    if (*op == BinOp::And && matches!(f, Form::False))
                        || (*op == BinOp::Or && matches!(f, Form::True))
                    {
                        return lv;
                    }
                }
                let rv = self.eval_expr_pure(rhs, state);
                if expr.ty.is_integer()
                    && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod)
                {
                    self.int_arith(&expr.ty, *op, lv, rv, state)
                } else {
                    self.combine_binary(*op, lv, rv)
                }
            }
            _ => SymVal::Opaque,
        }
    }

    pub(super) fn eval_expr(
        &mut self,
        expr: &mut TExpr,
        state: &mut SymState,
    ) -> Result<SymVal, CompileError> {
        let span = expr.span;
        let ty = expr.ty.clone();
        match &mut expr.kind {
            TExprKind::IntLit(v) => Ok(SymVal::Lin(LinExpr::constant(*v as i128))),
            TExprKind::BoolLit(true) => Ok(SymVal::Bool(Form::True)),
            TExprKind::BoolLit(false) => Ok(SymVal::Bool(Form::False)),
            TExprKind::FloatLit(_)
            | TExprKind::StrLit(_)
            | TExprKind::EncryptedStr { .. }
            | TExprKind::EncodedInt(_) => Ok(SymVal::Opaque),
            TExprKind::NullLit => Ok(SymVal::Null),
            TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => {
                if state.known_null.contains(slot) {
                    Ok(SymVal::Null)
                } else if let Some(v) = state.env.get(slot) {
                    Ok(v.clone())
                } else if state.non_null.contains(slot) {
                    Ok(SymVal::NonNull)
                } else {
                    Ok(SymVal::Opaque)
                }
            }
            TExprKind::Unary { op, expr: inner } => {
                let v = self.eval_expr(inner, state)?;
                match *op {
                    UnaryOp::Neg => {
                        if ty == Type::Int {
                            Ok(self.int_neg(v, &state))
                        } else {
                            Ok(match v {
                                SymVal::Lin(l) => l
                                    .scale(-1)
                                    .map(SymVal::Lin)
                                    .unwrap_or(SymVal::Opaque),
                                _ => SymVal::Opaque,
                            })
                        }
                    }
                    UnaryOp::Not => Ok(match v {
                        SymVal::Bool(f) => SymVal::Bool(f.negate()),
                        _ => SymVal::Opaque,
                    }),
                    UnaryOp::BitNot => Ok(SymVal::Opaque),
                }
            }
            TExprKind::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                lhs,
                rhs,
                ..
            } => {
                let is_and = *op == BinOp::And;
                let lv = self.eval_expr(lhs, state)?;
                let left_form = match lv {
                    SymVal::Bool(f) => f,
                    _ => Form::Opaque,
                };

                // Branch where the right-hand side is actually evaluated.
                let mut rhs_state = state.clone();
                rhs_state.assume(if is_and {
                    left_form.clone()
                } else {
                    left_form.negate()
                });
                super::stmt::apply_null_branch_facts(lhs, is_and, &mut rhs_state);
                let rhs_reachable = !is_path_unsat(&rhs_state.path_conds);

                // Branch where the left-hand side short-circuits the whole expression.
                let mut skip_state = state.clone();
                skip_state.assume(if is_and {
                    left_form.negate()
                } else {
                    left_form.clone()
                });
                super::stmt::apply_null_branch_facts(lhs, !is_and, &mut skip_state);
                let skip_reachable = !is_path_unsat(&skip_state.path_conds);

                let rhs_form = if rhs_reachable {
                    let rv = self.eval_expr(rhs, &mut rhs_state)?;
                    match rv {
                        SymVal::Bool(f) => f,
                        // Reachable RHS with an unknown/non-boolean value keeps
                        // uncertainty; neutral elements are only valid when the
                        // RHS is provably skipped (unreachable).
                        _ => Form::Opaque,
                    }
                } else if is_and {
                    Form::True
                } else {
                    Form::False
                };

                let result = if is_and {
                    Form::And(Box::new(left_form.clone()), Box::new(rhs_form))
                } else {
                    Form::Or(Box::new(left_form.clone()), Box::new(rhs_form))
                };

                if rhs_reachable && skip_reachable {
                    let (then_s, else_s) = if is_and {
                        (rhs_state, skip_state)
                    } else {
                        (skip_state, rhs_state)
                    };
                    self.merge_branches(state, &left_form, then_s, else_s);
                } else if rhs_reachable {
                    *state = rhs_state;
                } else if skip_reachable {
                    *state = skip_state;
                } else {
                    state.terminated = true;
                }
                Ok(SymVal::Bool(result))
            }
            TExprKind::Binary {
                op,
                lhs,
                rhs,
                check_div_zero,
            } => {
                let lv = self.eval_expr(lhs, state)?;
                let rv = self.eval_expr(rhs, state)?;
                if ty.is_integer() && matches!(*op, BinOp::Div | BinOp::Mod) {
                    self.verify_division_safety(&rv, state, span, check_div_zero)?;
                }
                // Model constant-divisor Euclidean division, modulo, and right-shift as exact linear bounds!
                if ty == Type::Int {
                    if let (SymVal::Lin(ref a), SymVal::Lin(ref b)) = (&lv, &rv) {
                        if let Some(c) = b.as_const() {
                            let divisor_opt = match *op {
                                BinOp::Div | BinOp::Mod if c > 0 => Some(c),
                                BinOp::Shr if (1..=30).contains(&c) => Some(1i128 << c),
                                _ => None,
                            };
                            if let Some(k) = divisor_opt {
                                if a.as_const().is_none() {
                                    let non_neg = a
                                        .scale(-1)
                                        .map(|neg| Form::Le(LinIneq { expr: neg }))
                                        .unwrap_or(Form::Opaque);
                                    if matches!(
                                        prove_implication(
                                            &state.path_conds,
                                            state.has_opaque_assumption,
                                            &non_neg,
                                        ),
                                        ProveOutcome::Proven
                                    ) {
                                        let q = self.fresh_sym("__div_q".to_string());
                                        let q_expr = LinExpr::var(q);
                                        if let Some(neg_q) = q_expr.scale(-1) {
                                            state.assume(Form::Le(LinIneq { expr: neg_q }));
                                        }
                                        if let Some(kq) = q_expr.scale(k) {
                                            // k*q <= a  <=>  k*q - a <= 0
                                            if let Some(lb) = kq.sub(a) {
                                                state.assume(Form::Le(LinIneq { expr: lb }));
                                            }
                                            // a <= k*q + (k - 1)  <=>  a - k*q - (k - 1) <= 0
                                            if let Some(ub) = a
                                                .sub(&kq)
                                                .and_then(|d| d.sub(&LinExpr::constant(k - 1)))
                                            {
                                                state.assume(Form::Le(LinIneq { expr: ub }));
                                            }
                                            if *op == BinOp::Mod {
                                                if let Some(rem) = a.sub(&kq) {
                                                    return Ok(SymVal::Lin(rem));
                                                }
                                            } else {
                                                return Ok(SymVal::Lin(q_expr));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                let result = if ty.is_integer()
                    && matches!(*op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod)
                {
                    self.int_arith(&ty, *op, lv, rv, state)
                } else {
                    self.combine_binary(*op, lv, rv)
                };
                Ok(result)
            }
            TExprKind::Cast { expr: inner, from_ty, .. } => {
                let v = self.eval_expr(inner, state)?;
                Ok(if ty == Type::U8 && from_ty.is_integer() {
                    cast_byte(v)
                } else {
                    SymVal::Opaque
                })
            }
            TExprKind::Call {
                callee_key,
                args,
                runtime_requires,
                ..
            } => self.verify_call(callee_key, args, runtime_requires, &ty, span, state),
            TExprKind::BuiltinPrint { args, .. } => {
                for a in args.iter_mut() {
                    self.eval_expr(a, state)?;
                }
                Ok(SymVal::Opaque)
            }
            TExprKind::BuiltinFree { ptr_expr, .. } => {
                self.eval_expr(ptr_expr, state)?;
                Ok(SymVal::Opaque)
            }
            TExprKind::IndexLoad {
                base,
                index,
                is_slice,
                check_bounds,
                ..
            } => {
                let bv = self.eval_expr(base, state)?;
                self.check_not_known_null(&bv, span)?;
                let iv = self.eval_expr(index, state)?;
                if *is_slice {
                    self.verify_bounds_safety(&bv, &iv, state, span, check_bounds)?;
                }
                Ok(SymVal::Opaque)
            }
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty,
            } => {
                let bv = self.eval_expr(base, state)?;
                self.check_not_known_null(&bv, span)?;
                if let SymVal::Obj(obj) = bv {
                    if let Some(v) = state.fields.get(&(obj, *offset)) {
                        return Ok(v.clone());
                    }
                    let name = format!("__field_{}_{}", obj, offset);
                    let v = if state.payload_objects.contains(&obj)
                        && matches!(field_ty, Type::Pointer(inner) if matches!(inner.as_ref(), Type::Struct(_, _)))
                    {
                        self.payload_object(state)
                    } else {
                        self.fresh_sym_for_type(name, field_ty, state)
                    };
                    state.fields.insert((obj, *offset), v.clone());
                    Ok(v)
                } else if base.ty.is_data_enum_with(self.layouts)
                    && matches!(field_ty, Type::Pointer(inner) if matches!(inner.as_ref(), Type::Struct(_, _)))
                {
                    Ok(self.payload_object(state))
                } else {
                    Ok(SymVal::Opaque)
                }
            }
            TExprKind::SliceLen { slice } => {
                let sv = self.eval_expr(slice, state)?;
                self.check_not_known_null(&sv, span)?;
                match sv {
                    SymVal::Slice(len_expr) => Ok(SymVal::Lin(len_expr)),
                    _ => {
                        let s = self.fresh_sym("__slice_field_len".to_string());
                        let l = LinExpr::var(s);
                        if let Some(neg_l) = l.scale(-1) {
                            state.assume(Form::Le(LinIneq { expr: neg_l }));
                        }
                        if let Some(ub) = l.sub(&LinExpr::constant(I64_MAX)) {
                            state.assume(Form::Le(LinIneq { expr: ub }));
                        }
                        Ok(SymVal::Lin(l))
                    }
                }
            }
            TExprKind::SlicePtr { slice } => {
                let sv = self.eval_expr(slice, state)?;
                self.check_not_known_null(&sv, span)?;
                Ok(SymVal::Opaque)
            }
            TExprKind::StrLen { expr: inner } => {
                self.eval_expr(inner, state)?;
                let s = self.fresh_sym("__str_len".to_string());
                let l = LinExpr::var(s);
                if let Some(neg_l) = l.scale(-1) {
                    state.assume(Form::Le(LinIneq { expr: neg_l }));
                }
                if let Some(ub) = l.sub(&LinExpr::constant(I64_MAX)) {
                    state.assume(Form::Le(LinIneq { expr: ub }));
                }
                Ok(SymVal::Lin(l))
            }
            TExprKind::StrBuild { parts, .. } => {
                for p in parts.iter_mut() {
                    self.eval_expr(p, state)?;
                }
                Ok(SymVal::NonNull)
            }
            TExprKind::NewArray {
                len,
                check_non_neg,
                ..
            } => {
                let lv = self.eval_expr(len, state)?;
                self.verify_non_neg_len(&lv, state, span, check_non_neg)?;
                Ok(SymVal::NonNull)
            }
            TExprKind::MakeSlice {
                len,
                check_non_neg,
                ..
            } => {
                let lv = self.eval_expr(len, state)?;
                self.verify_non_neg_len(&lv, state, span, check_non_neg)?;
                match lv {
                    SymVal::Lin(l) => Ok(SymVal::Slice(l)),
                    _ => {
                        let s = self.fresh_sym("__slice_len".to_string());
                        let l = LinExpr::var(s);
                        if let Some(neg_l) = l.scale(-1) {
                            state.assume(Form::Le(LinIneq { expr: neg_l }));
                        }
                        if let Some(ub) = l.sub(&LinExpr::constant(I64_MAX)) {
                            state.assume(Form::Le(LinIneq { expr: ub }));
                        }
                        Ok(SymVal::Slice(l))
                    }
                }
            }
            TExprKind::ArrayLit { elems, .. } => {
                for e in elems.iter_mut() {
                    self.eval_expr(e, state)?;
                }
                Ok(SymVal::Slice(LinExpr::constant(elems.len() as i128)))
            }
            TExprKind::FuncRef { .. } => Ok(SymVal::Opaque),
            TExprKind::CallIndirect { callee, args } => {
                self.eval_expr(callee, state)?;
                for a in args.iter_mut() {
                    self.eval_expr(a, state)?;
                }
                state.invalidate_all_fields();
                Ok(SymVal::Opaque)
            }
            TExprKind::NewStruct { field_inits, .. } => {
                let obj = self.fresh_sym("__obj_new".to_string());
                state.fresh_objs.insert(obj);
                for (offset, _, fexpr) in field_inits.iter_mut() {
                    let val = self.eval_expr(fexpr, state)?;
                    state.fields.insert((obj, *offset), val);
                }
                Ok(SymVal::Obj(obj))
            }
        }
    }

    pub(super) fn check_not_known_null(
        &mut self,
        val: &SymVal,
        span: Span,
    ) -> Result<(), CompileError> {
        if matches!(val, SymVal::Null) {
            self.record(
                "null safety",
                "ptr != null",
                span,
                ObligationStatus::Disproven,
                None,
            );
            return Err(CompileError::with_span(
                "E0409",
                &self.file,
                &self.source,
                span,
                "null pointer dereference",
            )
            .with_hint("guard with `if ptr != null` before accessing fields or elements"));
        }
        Ok(())
    }

    fn verify_non_neg_len(
        &mut self,
        len_val: &SymVal,
        state: &SymState,
        span: Span,
        check_non_neg: &mut bool,
    ) -> Result<(), CompileError> {
        let goal = match len_val {
            SymVal::Lin(l) => l
                .scale(-1)
                .map(|neg| Form::Le(LinIneq { expr: neg }))
                .unwrap_or(Form::Opaque),
            _ => Form::Opaque,
        };
        match prove_implication(&state.path_conds, state.has_opaque_assumption, &goal) {
            ProveOutcome::Proven => {
                *check_non_neg = false;
                self.record(
                    "allocation size",
                    "len >= 0",
                    span,
                    ObligationStatus::Proven,
                    None,
                );
            }
            ProveOutcome::Disproven(model) => {
                let ce = self.format_model(&model);
                let definitely_neg = matches!(
                    prove_implication(
                        &state.path_conds,
                        state.has_opaque_assumption,
                        &goal.negate(),
                    ),
                    ProveOutcome::Proven
                );
                if definitely_neg || self.mode == VerifyMode::Strict {
                    self.record(
                        "allocation size",
                        "len >= 0",
                        span,
                        ObligationStatus::Disproven,
                        Some(ce.clone()),
                    );
                    return Err(CompileError::with_span(
                        "E0405",
                        &self.file,
                        &self.source,
                        span,
                        "allocation length must be non-negative (len >= 0)",
                    )
                    .with_counterexample(ce)
                    .with_hint("add `requires len >= 0` or guard with `if len >= 0`"));
                }
                *check_non_neg = true;
                self.record(
                    "allocation size",
                    "len >= 0",
                    span,
                    ObligationStatus::RuntimeChecked,
                    None,
                );
            }
            ProveOutcome::Unknown => {
                if self.mode == VerifyMode::Strict {
                    return Err(CompileError::with_span(
                        "E0405",
                        &self.file,
                        &self.source,
                        span,
                        "cannot statically prove allocation length >= 0 in strict mode",
                    )
                    .with_hint("add `requires len >= 0` or guard with `if len >= 0`"));
                }
                *check_non_neg = true;
                self.record(
                    "allocation size",
                    "len >= 0",
                    span,
                    ObligationStatus::RuntimeChecked,
                    None,
                );
            }
        }
        Ok(())
    }

    pub(super) fn verify_bounds_safety(
        &mut self,
        base_val: &SymVal,
        idx_val: &SymVal,
        state: &SymState,
        span: Span,
        check_bounds: &mut bool,
    ) -> Result<(), CompileError> {
        let goal = match (base_val, idx_val) {
            (SymVal::Slice(len), SymVal::Lin(idx)) => match (
                idx.scale(-1),
                idx.sub(len).and_then(|d| d.add(&LinExpr::constant(1))),
            ) {
                (Some(ge0), Some(lt_len)) => Form::And(
                    Box::new(Form::Le(LinIneq { expr: ge0 })),
                    Box::new(Form::Le(LinIneq { expr: lt_len })),
                ),
                _ => Form::Opaque,
            },
            _ => Form::Opaque,
        };

        match prove_implication(&state.path_conds, state.has_opaque_assumption, &goal) {
            ProveOutcome::Proven => {
                *check_bounds = false;
                self.record(
                    "array bounds",
                    "0 <= idx && idx < len",
                    span,
                    ObligationStatus::Proven,
                    None,
                );
            }
            ProveOutcome::Disproven(model) => {
                let ce = self.format_model(&model);
                let definitely_oob = matches!(
                    prove_implication(
                        &state.path_conds,
                        state.has_opaque_assumption,
                        &goal.negate(),
                    ),
                    ProveOutcome::Proven
                );
                if definitely_oob || self.mode == VerifyMode::Strict {
                    self.record(
                        "array bounds",
                        "0 <= idx && idx < len",
                        span,
                        ObligationStatus::Disproven,
                        Some(ce.clone()),
                    );
                    return Err(CompileError::with_span(
                        "E0405",
                        &self.file,
                        &self.source,
                        span,
                        "array index out of bounds (0 <= idx && idx < len)",
                    )
                    .with_counterexample(ce)
                    .with_hint("guard with `if i >= 0 && i < arr.len` or add a loop `invariant`"));
                }
                *check_bounds = true;
                self.record(
                    "array bounds",
                    "0 <= idx && idx < len",
                    span,
                    ObligationStatus::RuntimeChecked,
                    None,
                );
            }
            ProveOutcome::Unknown => {
                if self.mode == VerifyMode::Strict {
                    return Err(CompileError::with_span(
                        "E0405",
                        &self.file,
                        &self.source,
                        span,
                        "cannot statically prove array bounds in strict mode",
                    )
                    .with_hint("add a loop `invariant i >= 0 && i <= arr.len` or `requires` clause"));
                }
                *check_bounds = true;
                self.record(
                    "array bounds",
                    "0 <= idx && idx < len",
                    span,
                    ObligationStatus::RuntimeChecked,
                    None,
                );
            }
        }
        Ok(())
    }

    fn verify_division_safety(
        &mut self,
        rv: &SymVal,
        state: &SymState,
        span: Span,
        check_div_zero: &mut bool,
    ) -> Result<(), CompileError> {
        let goal = match rv {
            SymVal::Lin(r) | SymVal::Diff(r, _) => lin_neq_zero(r),
            _ => Form::Opaque,
        };
        match prove_implication(&state.path_conds, state.has_opaque_assumption, &goal) {
            ProveOutcome::Proven => {
                *check_div_zero = false;
                self.record(
                    "division safety",
                    "divisor != 0",
                    span,
                    ObligationStatus::Proven,
                    None,
                );
            }
            ProveOutcome::Disproven(model) => {
                let ce = self.format_model(&model);
                let is_definitely_zero = match rv {
                    SymVal::Lin(r) | SymVal::Diff(r, _) => matches!(
                        prove_implication(
                            &state.path_conds,
                            state.has_opaque_assumption,
                            &lin_eq_zero(r),
                        ),
                        ProveOutcome::Proven
                    ),
                    _ => false,
                };
                if is_definitely_zero || self.mode == VerifyMode::Strict {
                    self.record(
                        "division safety",
                        "divisor != 0",
                        span,
                        ObligationStatus::Disproven,
                        Some(ce.clone()),
                    );
                    return Err(CompileError::with_span(
                        "E0404",
                        &self.file,
                        &self.source,
                        span,
                        "possible division by zero",
                    )
                    .with_counterexample(ce)
                    .with_hint("add `requires divisor != 0` or guard with `if divisor != 0`"));
                }
                *check_div_zero = true;
                self.record(
                    "division safety",
                    "divisor != 0",
                    span,
                    ObligationStatus::RuntimeChecked,
                    None,
                );
            }
            ProveOutcome::Unknown => {
                if self.mode == VerifyMode::Strict {
                    return Err(CompileError::with_span(
                        "E0404",
                        &self.file,
                        &self.source,
                        span,
                        "cannot statically prove divisor != 0 in strict mode",
                    )
                    .with_hint("guard with `if divisor != 0` or add a `requires` clause"));
                }
                *check_div_zero = true;
                self.record(
                    "division safety",
                    "divisor != 0",
                    span,
                    ObligationStatus::RuntimeChecked,
                    None,
                );
            }
        }
        Ok(())
    }

    // Match bindings can guard a field and then use it, e.g. an entry count
    // before get(0). A payload is not a new allocation. Its initial fields are
    // unknown and it may alias anything already reachable by the caller.
    fn payload_object(&mut self, state: &mut SymState) -> SymVal {
        let obj = self.fresh_sym("__payload".into());
        for other in super::collect_entry_objs(state) {
            state.add_may_alias(obj, other);
        }
        state.payload_objects.insert(obj);
        SymVal::Obj(obj)
    }

    fn verify_call(
        &mut self,
        callee_key: &str,
        args: &mut [TExpr],
        runtime_requires: &mut Vec<(TExpr, String)>,
        ret_ty: &Type,
        span: Span,
        state: &mut SymState,
    ) -> Result<SymVal, CompileError> {
        let mut arg_vals = Vec::with_capacity(args.len());
        for a in args.iter_mut() {
            arg_vals.push(self.eval_expr(a, state)?);
        }
        let summary = self.summaries.get(callee_key).cloned();
        let Some(callee) = self.registry.get(callee_key).cloned() else {
            super::summary::invalidate_call_args(state, &arg_vals);
            return Ok(SymVal::Opaque);
        };

        let mut call_env = HashMap::new();
        for (idx, av) in arg_vals.iter().enumerate() {
            call_env.insert(idx, av.clone());
        }
        let call_state = SymState {
            env: call_env,
            path_conds: state.path_conds.clone(),
            has_opaque_assumption: state.has_opaque_assumption,
            terminated: false,
            known_null: HashSet::new(),
            non_null: HashSet::new(),
            fields: state.fields.clone(),
            aliases: state.aliases.clone(),
            fresh_objs: state.fresh_objs.clone(),
            payload_objects: state.payload_objects.clone(),
            deep_mutation: state.deep_mutation,
        };

        for req in &callee.requires {
            let goal = self.eval_bool_pure(&req.expr, &call_state);
            let mut needs_rt = false;
            let kind = format!("call requires {}", callee.display_name);
            self.check_obligation(
                &kind,
                &req.raw_text,
                span,
                state,
                &goal,
                &mut needs_rt,
                "E0402",
            )?;
            if needs_rt {
                // Keep the contract expression in callee parameter-slot form; the
                // memory lowering pass substitutes the once-evaluated argument temps.
                runtime_requires.push((
                    req.expr.clone(),
                    format!(
                        "precondition '{}' of '{}' failed at {}:{}",
                        req.raw_text, callee.display_name, self.file, span.line
                    ),
                ));
            }
        }

        let selected = if callee.is_extern {
            None
        } else {
            summary.as_ref().and_then(|s| {
                super::summary::select_scenario(s, state, &arg_vals).map(|sc| (s, sc))
            })
        };

        let ret_struct = matches!(
            ret_ty,
            Type::Pointer(inner) if matches!(inner.as_ref(), Type::Struct(_, _))
        );
        let snapshot = state.clone();
        let mut ret_obj: Option<usize> = None;
        let ret_val = if ret_struct {
            if let Some((_, scenario)) = selected {
                if let Some(pidx) = scenario.return_param {
                    match arg_vals.get(pidx) {
                        Some(val @ SymVal::Obj(obj)) => {
                            ret_obj = Some(*obj);
                            val.clone()
                        }
                        _ => SymVal::Opaque,
                    }
                } else if let Some(fields) = &scenario.return_fields {
                    let obj = self.fresh_sym(format!("__obj_ret_{}", callee.display_name));
                    state.fresh_objs.insert(obj);
                    super::summary::initialize_return_fields(
                        fields,
                        &scenario.inputs,
                        state,
                        &snapshot,
                        &arg_vals,
                        obj,
                    );
                    ret_obj = Some(obj);
                    SymVal::Obj(obj)
                } else {
                    SymVal::Opaque
                }
            } else {
                SymVal::Opaque
            }
        } else {
            self.fresh_sym_for_type(format!("__ret_{}", callee.display_name), ret_ty, state)
        };

        if let Some((summary, scenario)) = selected {
            super::summary::apply_call_effects(
                scenario,
                &summary.struct_params,
                state,
                &arg_vals,
            );
        } else {
            // Unknown/extern call or an alias partition without a summary:
            // invalidate every object that may alias an actual argument.
            super::summary::invalidate_call_args(state, &arg_vals);
        }

        // A call may reach a bound pointer through the original enum or an
        // unresolved struct pointer. Such argument paths have no object ID
        // in the call summary, so discard facts about their possible targets.
        if !state.payload_objects.is_empty() && args.iter().zip(&arg_vals).any(|(arg, val)| {
            arg.ty.is_data_enum_with(self.layouts)
                || (matches!(val, SymVal::Opaque) && matches!(arg.ty, Type::Ptr | Type::Pointer(_)))
        }) {
            let roots: Vec<_> = state.payload_objects.iter().copied().map(SymVal::Obj).collect();
            super::summary::invalidate_call_args(state, &roots);
        }

        if !callee.ensures.is_empty() {
            let mut post_state = call_state;
            post_state.fields = state.fields.clone();
            post_state.path_conds = state.path_conds.clone();
            post_state.aliases = state.aliases.clone();
            post_state.fresh_objs = state.fresh_objs.clone();
            post_state.deep_mutation = state.deep_mutation;
            if let Some(res_slot) = callee.result_slot {
                post_state.env.insert(res_slot, ret_val.clone());
            }
            for ens in &callee.ensures {
                let f = self.eval_bool_pure(&ens.expr, &post_state);
                state.assume(f);
            }
        }

        let _ = ret_obj;
        Ok(ret_val)
    }

    pub(super) fn combine_binary(&self, op: BinOp, lv: SymVal, rv: SymVal) -> SymVal {
        if matches!(op, BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte) {
            match (&lv, &rv) {
                (SymVal::Diff(d, width), SymVal::Lin(b)) => {
                    return self.compare_difference(op, d, *width, b, false);
                }
                (SymVal::Lin(a), SymVal::Diff(d, width)) => {
                    return self.compare_difference(op, d, *width, a, true);
                }
                (SymVal::Diff(a, ta), SymVal::Diff(b, tb)) if a == b && ta == tb => {
                    return SymVal::Bool(if matches!(op, BinOp::Eq | BinOp::Lte | BinOp::Gte) {
                        Form::True
                    } else {
                        Form::False
                    });
                }
                _ => {}
            }
        }
        match op {
            BinOp::Add => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => a.add(&b).map(SymVal::Lin).unwrap_or(SymVal::Opaque),
                _ => SymVal::Opaque,
            },
            BinOp::Sub => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => a.sub(&b).map(SymVal::Lin).unwrap_or(SymVal::Opaque),
                _ => SymVal::Opaque,
            },
            BinOp::Mul => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => {
                    if let Some(c) = a.as_const() {
                        b.scale(c).map(SymVal::Lin).unwrap_or(SymVal::Opaque)
                    } else if let Some(c) = b.as_const() {
                        a.scale(c).map(SymVal::Lin).unwrap_or(SymVal::Opaque)
                    } else {
                        SymVal::Opaque
                    }
                }
                _ => SymVal::Opaque,
            },
            BinOp::Div => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => match (a.as_const(), b.as_const()) {
                    (Some(ca), Some(cb)) if cb != 0 => SymVal::Lin(LinExpr::constant(ca / cb)),
                    _ => SymVal::Opaque,
                },
                _ => SymVal::Opaque,
            },
            BinOp::Mod => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => match (a.as_const(), b.as_const()) {
                    (Some(ca), Some(cb)) if cb != 0 => SymVal::Lin(LinExpr::constant(ca % cb)),
                    _ => SymVal::Opaque,
                },
                _ => SymVal::Opaque,
            },
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                SymVal::Opaque
            }
            BinOp::Lt => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => a
                    .sub(&b)
                    .and_then(|d| d.add(&LinExpr::constant(1)))
                    .map(|expr| SymVal::Bool(Form::Le(LinIneq { expr })))
                    .unwrap_or(SymVal::Bool(Form::Opaque)),
                _ => SymVal::Bool(Form::Opaque),
            },
            BinOp::Lte => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => a
                    .sub(&b)
                    .map(|expr| SymVal::Bool(Form::Le(LinIneq { expr })))
                    .unwrap_or(SymVal::Bool(Form::Opaque)),
                _ => SymVal::Bool(Form::Opaque),
            },
            BinOp::Gt => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => b
                    .sub(&a)
                    .and_then(|d| d.add(&LinExpr::constant(1)))
                    .map(|expr| SymVal::Bool(Form::Le(LinIneq { expr })))
                    .unwrap_or(SymVal::Bool(Form::Opaque)),
                _ => SymVal::Bool(Form::Opaque),
            },
            BinOp::Gte => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => b
                    .sub(&a)
                    .map(|expr| SymVal::Bool(Form::Le(LinIneq { expr })))
                    .unwrap_or(SymVal::Bool(Form::Opaque)),
                _ => SymVal::Bool(Form::Opaque),
            },
            BinOp::Eq => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => match (a.sub(&b), b.sub(&a)) {
                    (Some(d1), Some(d2)) => SymVal::Bool(Form::And(
                        Box::new(Form::Le(LinIneq { expr: d1 })),
                        Box::new(Form::Le(LinIneq { expr: d2 })),
                    )),
                    _ => SymVal::Bool(Form::Opaque),
                },
                (SymVal::Term(a), SymVal::Term(b)) => SymVal::Bool(if a == b {
                    Form::True
                } else {
                    Form::Opaque
                }),
                _ => SymVal::Bool(Form::Opaque),
            },
            BinOp::Neq => match (lv, rv) {
                (SymVal::Lin(a), SymVal::Lin(b)) => match (
                    a.sub(&b).and_then(|d| d.add(&LinExpr::constant(1))),
                    b.sub(&a).and_then(|d| d.add(&LinExpr::constant(1))),
                ) {
                    (Some(d1), Some(d2)) => SymVal::Bool(Form::Or(
                        Box::new(Form::Le(LinIneq { expr: d1 })),
                        Box::new(Form::Le(LinIneq { expr: d2 })),
                    )),
                    _ => SymVal::Bool(Form::Opaque),
                },
                (SymVal::Term(a), SymVal::Term(b)) => SymVal::Bool(if a == b {
                    Form::False
                } else {
                    Form::Opaque
                }),
                _ => SymVal::Bool(Form::Opaque),
            },
            BinOp::And => match (lv, rv) {
                (SymVal::Bool(a), SymVal::Bool(b)) => {
                    SymVal::Bool(Form::And(Box::new(a), Box::new(b)))
                }
                _ => SymVal::Bool(Form::Opaque),
            },
            BinOp::Or => match (lv, rv) {
                (SymVal::Bool(a), SymVal::Bool(b)) => {
                    SymVal::Bool(Form::Or(Box::new(a), Box::new(b)))
                }
                _ => SymVal::Bool(Form::Opaque),
            },
        }
    }
}
