//! Evaluates an expression: its value, its effects and what it has to prove.
use crate::diagnostics::CompileError;
use crate::prover::checks::Check;
use crate::prover::linear::{Form, LinExpr};
use crate::prover::prepare::is_replaced;
use crate::prover::solver::Origin;
use crate::prover::walk::each_expr;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type};

use super::objects::Identity;
use super::claim::Claim;
use super::values::MAX_BYTES;
use super::{FnVerifier, SymState, SymVal};

impl<'a> FnVerifier<'a> {
    pub(super) fn eval(
        &mut self,
        expr: &'a TExpr,
        state: &mut SymState,
    ) -> Result<SymVal, CompileError> {
        let span = expr.span;
        Ok(match &expr.kind {
            TExprKind::IntLit(v) => SymVal::Lin(LinExpr::constant(expr.ty.number(*v))),
            TExprKind::BoolLit(true) => SymVal::Bool(Form::True),
            TExprKind::BoolLit(false) => SymVal::Bool(Form::False),
            TExprKind::StrLit(text) => self.literal(text),
            TExprKind::NullLit => SymVal::Null,
            TExprKind::FloatLit(_)
            | TExprKind::EncryptedStr { .. }
            | TExprKind::EncodedInt(_) => SymVal::Opaque,
            TExprKind::FuncRef { target_sym } => self.symbol_address(target_sym, &expr.ty),
            TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => {
                state.env.get(slot).cloned().unwrap_or(SymVal::Opaque)
            }
            TExprKind::Unary { op, expr: inner } => {
                let val = self.eval(inner, state)?;
                self.unary(*op, &expr.ty, val, state)
            }
            TExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
                SymVal::Bool(self.short_circuit(*op == BinOp::And, lhs, rhs, state)?)
            }
            TExprKind::Binary { op, lhs, rhs, .. } => {
                let lv = self.eval(lhs, state)?;
                let rv = self.eval(rhs, state)?;
                if expr.ty.is_integer() && matches!(op, BinOp::Div | BinOp::Mod) && !self.in_contract {
                    let zero = LinExpr::constant(0);
                    let goal = match &rv {
                        SymVal::Lin(r) | SymVal::Diff(r, _) => Form::ne(r, &zero),
                        _ => Form::Opaque,
                    };
                    self.oblige(state, goal, Claim::Divisor, span, (span, Check::Divisor))?;
                }
                self.binary(*op, &expr.ty, lv, rv, state)
            }
            TExprKind::Cast { expr: inner, from_ty, to_ty } => {
                let val = self.eval(inner, state)?;
                if *from_ty == Type::Int && !self.in_contract {
                    let number = self.settle(&val);
                    if let Some(goal) = self.world.enums.is_variant(to_ty, number.as_ref()) {
                        let site = (span, Check::Variant);
                        self.oblige(state, goal, Claim::Cast { ty: to_ty }, span, site)?;
                    }
                }
                if let (SymVal::Lin(number), Some(_)) = (&val, self.world.enums.range(from_ty)) {
                    // The range alone does not tell about gaps.
                    if number.as_const().is_none() {
                        state.assume(self.world.enums.is_variant(from_ty, Some(number)).unwrap_or(Form::True));
                    }
                }
                self.cast(state, val, from_ty, to_ty)
            }
            TExprKind::Call { callee_key, args, by_index, .. } => {
                self.call((callee_key, *by_index), args, &expr.ty, span, state)?
            }
            TExprKind::CallIndirect { callee, args } => {
                if let Some(place) = expr.taken_place() {
                    return self.take(place, state);
                }
                let value = self.eval(callee, state)?;
                self.check_filled(callee, &value, span, state)?;
                self.call_blind(args, None, &expr.ty, self.world.indirect_effects(), state)?
            }
            TExprKind::BuiltinPrint { args, .. } => {
                for arg in args {
                    self.eval(arg, state)?;
                }
                SymVal::Opaque
            }
            TExprKind::BuiltinFree { ptr_expr, .. } => {
                self.eval(ptr_expr, state)?;
                SymVal::Opaque
            }
            TExprKind::IndexLoad { base, index, elem_ty, is_slice, .. } => {
                let mut from = self.eval(base, state)?;
                let at = self.eval(index, state)?;
                if let (SymVal::Obj(obj), TExprKind::IntLit(0), false) = (&from, &index.kind, is_slice) {
                    // The struct that `p` leads to, as in `p.x`.
                    if self.world.struct_id(&expr.ty) == Some(self.objects[*obj].ty) {
                        return Ok(from);
                    }
                }
                if is_replaced(self.world, base, std::slice::from_ref(index)) {
                    from = SymVal::Opaque;
                }
                self.access(state, &from, &at, elem_ty, *is_slice, (span, Check::Load))?;
                self.place(state, &from, "__qed_elem", &expr.ty)
            }
            TExprKind::FieldLoad { base, offset, field_ty } => {
                let owner = self.eval(base, state)?;
                self.check_not_null(&owner, span)?;
                match owner {
                    SymVal::Obj(obj) => self.load_field(state, obj, *offset, field_ty),
                    owner => self.place(state, &owner, "__qed_field", field_ty),
                }
            }
            TExprKind::SliceLen { slice } => {
                let val = self.eval(slice, state)?;
                self.check_not_null(&val, span)?;
                match val {
                    SymVal::Slice(len) => SymVal::Lin(len),
                    _ => SymVal::Lin(self.symbol("__qed_len".into(), (0, MAX_BYTES), Origin::Lost)),
                }
            }
            TExprKind::SlicePtr { slice } => {
                let val = self.eval(slice, state)?;
                self.check_not_null(&val, span)?;
                let Type::Slice(elem) = &slice.ty else { return Ok(SymVal::Opaque) };
                let bytes = self.elem_bytes(elem);
                match val {
                    SymVal::Slice(len) => len.scale(bytes).map_or(SymVal::Opaque, |bytes| {
                        SymVal::Raw { bytes, exact: true }
                    }),
                    _ => SymVal::Opaque,
                }
            }
            TExprKind::StrLen { expr: inner } => {
                let val = self.eval(inner, state)?;
                SymVal::Lin(self.text_len(state, &val))
            }
            TExprKind::StrBuild { parts, .. } => self.build_text(parts, state)?,
            TExprKind::NewArray { elem_ty, len, .. } => {
                let len = self.allocate(len, elem_ty, expr, state)?;
                len.scale(self.elem_bytes(elem_ty)).map_or(SymVal::NonNull, |bytes| {
                    SymVal::Raw { bytes, exact: true }
                })
            }
            TExprKind::MakeSlice { elem_ty, len, .. } => {
                SymVal::Slice(self.allocate(len, elem_ty, expr, state)?)
            }
            TExprKind::ArrayLit { elems, .. } => {
                for elem in elems {
                    let val = self.eval(elem, state)?;
                    self.expose(state, &val);
                }
                SymVal::Slice(LinExpr::constant(elems.len() as i128))
            }
            TExprKind::NewStruct { field_inits, .. } => self.new_struct(field_inits, expr, state)?,
        })
    }

    /// The right operand runs only if the left one does not decide the result.
    fn short_circuit(
        &mut self,
        is_and: bool,
        lhs: &'a TExpr,
        rhs: &'a TExpr,
        state: &mut SymState,
    ) -> Result<Form, CompileError> {
        let left = self.eval(lhs, state)?.form();
        if self.in_contract {
            // Contracts do not write, so there are no states to join.
            return Ok(match left {
                Form::False if is_and => left,
                Form::True if !is_and => left,
                _ => {
                    let right = self.eval(rhs, state)?.form();
                    if is_and { Form::and(left, right) } else { Form::or(left, right) }.bounded()
                }
            });
        }

        let mut run = self.branch(state, lhs, &left, is_and);
        let mut skip = self.branch(state, lhs, &left, !is_and);
        let right = if run.terminated {
            // Neutral for the operator, as the left operand decides.
            if is_and { Form::True } else { Form::False }
        } else {
            self.eval(rhs, &mut run)?.form()
        };
        if !run.terminated && !skip.terminated && self.only_reads(rhs) {
            // Nothing was written, so the names of the fields that the right side
            // has read hold here as well: `i < 0 || i >= v.len`.
            for (key, val) in &run.fields {
                skip.fields.entry(*key).or_insert_with(|| val.clone());
            }
        }
        if is_and {
            self.join(state, &left, run, skip);
            Ok(Form::and(left, right).bounded())
        } else {
            self.join(state, &left, skip, run);
            Ok(Form::or(left, right).bounded())
        }
    }

    fn only_reads(&self, expr: &TExpr) -> bool {
        let mut simple = true;
        each_expr(expr, &mut |e| {
            simple &= matches!(
                e.kind,
                TExprKind::LoadLocal(_)
                    | TExprKind::IntLit(_)
                    | TExprKind::Binary { .. }
                    | TExprKind::FieldLoad { .. }
                    | TExprKind::SliceLen { .. }
            );
        });
        simple
    }

    /// The state in which a condition came out as `outcome`.
    pub(super) fn branch(
        &mut self,
        state: &SymState,
        cond: &TExpr,
        form: &Form,
        outcome: bool,
    ) -> SymState {
        let mut taken = state.clone();
        taken.assume(if outcome { form.clone() } else { form.negate() });
        narrow_null(cond, outcome, &mut taken);
        taken.terminated = self.unreachable(&taken);
        taken
    }

    /// Proves a length and returns it. An allocation that does not fit into
    /// the address space traps, so afterwards the length is known to be sane.
    fn allocate(
        &mut self,
        len: &'a TExpr,
        elem: &Type,
        expr: &TExpr,
        state: &mut SymState,
    ) -> Result<LinExpr, CompileError> {
        let val = self.eval(len, state)?;
        let max = MAX_BYTES / self.elem_bytes(elem);
        let len = self.settle(&val);
        if !self.in_contract {
            let goal = len.as_ref().map_or(Form::Opaque, Form::non_negative);
            self.oblige(state, goal, Claim::Length, expr.span, (expr.span, Check::Length))?;
        }
        let Some(len) = len else {
            return Ok(self.symbol("__qed_len".into(), (0, max), Origin::Lost));
        };
        let limit = Form::le(&len, &LinExpr::constant(max));
        // A contract may skip the allocation, or not run at all.
        if !self.in_contract && !self.proven(state, &limit) {
            state.assume(limit);
        }
        Ok(len)
    }

    /// The length of the result is the sum of its parts if all are strings
    /// that end where their bytes do.
    fn build_text(&mut self, parts: &'a [TExpr], state: &mut SymState) -> Result<SymVal, CompileError> {
        let mut total = Some(LinExpr::constant(0));
        for part in parts {
            let val = self.eval(part, state)?;
            let cut = matches!(&part.kind, TExprKind::StrLit(text) if text.contains('\0'));
            let len = (part.ty == Type::Str && !cut).then(|| self.text_len(state, &val));
            total = total.zip(len).and_then(|(sum, len)| sum.add(&len));
        }
        let id = self.new_string(None);
        if let Some(total) = total {
            state.text.insert(id, total.clone());
            state.room.insert(id, total);
        }
        Ok(SymVal::Str(id))
    }

    fn new_struct(
        &mut self,
        inits: &'a [(usize, Type, TExpr)],
        expr: &TExpr,
        state: &mut SymState,
    ) -> Result<SymVal, CompileError> {
        let mut vals = Vec::with_capacity(inits.len());
        for (offset, ty, init) in inits {
            let val = self.eval(init, state)?;
            self.watch_write(state, &expr.ty, *offset, &val);
            // An inline struct is copied when it is stored. Do it now, before
            // the next initializer can change the source.
            let val = match self.world.struct_id(ty) {
                Some(id) => SymVal::Obj(self.copy_struct(state, &val, id)),
                None => val,
            };
            self.expose(state, &val);
            vals.push((*offset, ty, val));
        }
        let target = if let Type::Pointer(inner) = &expr.ty { inner } else { &expr.ty };
        // The payload of a data enum is not tracked.
        let Some(id) = self.world.struct_id(target) else { return Ok(SymVal::Opaque) };
        let obj = self.new_object(id, Identity::New);
        for (offset, ty, val) in vals {
            self.init_field(state, obj, offset, ty, val);
        }
        Ok(SymVal::Obj(obj))
    }

    pub(super) fn check_not_null(&mut self, val: &SymVal, span: crate::diagnostics::Span) -> Result<(), CompileError> {
        if !matches!(val, SymVal::Null) || self.in_contract {
            return Ok(());
        }
        let status = crate::prover::report::ObligationStatus::Disproven;
        self.record_as("null safety", "ptr != null", span, status, None);
        Err(self
            .error("E0409", span, "null pointer dereference")
            .with_hint("guard with `if ptr != null` before accessing fields or elements"))
    }
}

/// A comparison of a local with null decides it in both branches.
fn narrow_null(cond: &TExpr, outcome: bool, state: &mut SymState) {
    let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind else { return };
    let slot = match (&lhs.kind, &rhs.kind) {
        (TExprKind::LoadLocal(s), TExprKind::NullLit)
        | (TExprKind::NullLit, TExprKind::LoadLocal(s)) => *s,
        _ => return,
    };
    let is_null = match op {
        BinOp::Eq => outcome,
        BinOp::Neq => !outcome,
        _ => return,
    };
    if is_null {
        state.env.insert(slot, SymVal::Null);
    } else if matches!(state.env.get(&slot), Some(SymVal::Null | SymVal::Opaque) | None) {
        state.env.insert(slot, SymVal::NonNull);
    }
}
