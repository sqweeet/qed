//! Expressions. Each one becomes setup statements and an expression to
//! evaluate after them, together with what is known about its value.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::super::build::{int, not, store, when};
use super::super::value::{Owns, Val};
use super::place::with_object;
use super::{Analyzer, Res};

impl<'a> Analyzer<'a> {
    /// Evaluates an operand that is only read. An owned temporary stays alive
    /// until the statement ends.
    pub(super) fn operand(&mut self, expr: &TExpr, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        let res = self.expr(expr, out)?;
        self.check_alive(&res.val, expr.span)?;
        Ok(self.keep_temp(res, out))
    }

    pub(super) fn expr(&mut self, expr: &TExpr, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        let (ty, span) = (expr.ty.clone(), expr.span);
        let plain = |kind| Res { expr: TExpr { kind, ty: ty.clone(), span }, val: Val::none() };
        Ok(match &expr.kind {
            TExprKind::StrLit(_) | TExprKind::EncryptedStr { .. } => {
                Res { expr: expr.clone(), val: Val::literal() }
            }
            // A constant array.
            TExprKind::FuncRef { .. } if matches!(ty, Type::Slice(_)) => {
                Res { expr: expr.clone(), val: Val::literal() }
            }
            TExprKind::IntLit(_)
            | TExprKind::EncodedInt(_)
            | TExprKind::FloatLit(_)
            | TExprKind::BoolLit(_)
            | TExprKind::NullLit
            | TExprKind::FuncRef { .. } => Res { expr: expr.clone(), val: Val::none() },
            TExprKind::LoadLocal(slot) => {
                let res = self.load_local(*slot, expr)?;
                Res { val: self.copied(res.val, &ty), ..res }
            }
            // The branches of an `if` or `match` with a value disagree on who
            // owns it. The slot keeps its share, like any other local.
            TExprKind::Move { slot }
                if self.is_hidden(*slot)
                    && expr.ty != Type::Str
                    && self.state.slot(*slot).owns == Owns::Maybe =>
            {
                let kind = TExprKind::LoadLocal(*slot);
                self.load_local(*slot, &TExpr { kind, ..expr.clone() })?
            }
            TExprKind::Move { slot } => self.explicit_move(*slot, expr, out)?,
            TExprKind::Unary { op, expr } => {
                let expr = Box::new(self.operand(expr, out)?.expr);
                plain(TExprKind::Unary { op: *op, expr })
            }
            TExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
                self.short_circuit(*op, lhs, rhs, expr, out)?
            }
            TExprKind::Binary { op, lhs, rhs, check_div_zero } => {
                let [lhs, rhs] = self.reads([lhs, rhs], out)?;
                plain(TExprKind::Binary {
                    op: *op,
                    lhs: Box::new(lhs.expr),
                    rhs: Box::new(rhs.expr),
                    check_div_zero: *check_div_zero,
                })
            }
            TExprKind::Cast { expr: inner, from_ty, to_ty } => self.cast(inner, from_ty, to_ty, span, out)?,
            TExprKind::Call { .. } => self.call(expr, out)?,
            TExprKind::CallIndirect { callee, args } => self.call_indirect(callee, args, expr, out)?,
            TExprKind::BuiltinPrint { newline, stderr, args } => self.print(*newline, *stderr, args, span, out)?,
            TExprKind::BuiltinFree { ptr_expr, .. } => {
                self.free(ptr_expr, span, out)?;
                Res { expr: int(0, span), val: Val::none() }
            }
            TExprKind::IndexLoad { .. } => self.element_of(expr, out)?.0,
            TExprKind::FieldLoad { base, offset, .. } => {
                let source = self.inner_field(base, *offset).map_or(&**base, |(source, _)| source);
                self.field_from(expr, out, &mut |this, out| this.object(source, out))?
            }
            TExprKind::SliceLen { slice } => {
                let slice = Box::new(self.operand(slice, out)?.expr);
                plain(TExprKind::SliceLen { slice })
            }
            TExprKind::StrLen { expr } => {
                let expr = Box::new(self.operand(expr, out)?.expr);
                plain(TExprKind::StrLen { expr })
            }
            TExprKind::SlicePtr { slice } => {
                let slice = self.operand(slice, out)?;
                self.note_raw(&slice.val);
                let kind = TExprKind::SlicePtr { slice: Box::new(slice.expr) };
                Res { expr: TExpr { kind, ty, span }, val: slice.val }
            }
            TExprKind::StrBuild { parts, specs, .. } => {
                let parts: Vec<&TExpr> = parts.iter().collect();
                let parts = self.read_all(&parts, out)?;
                let arena_slot = self.arena_slot();
                let parts = parts.into_iter().map(|p| p.expr).collect();
                let kind = TExprKind::StrBuild { parts, specs: specs.clone(), arena_slot };
                Res { val: self.allocated(arena_slot, &ty), expr: TExpr { kind, ty, span } }
            }
            TExprKind::NewArray { elem_ty, len, check_non_neg, .. } => {
                let len = Box::new(self.operand(len, out)?.expr);
                let (elem_ty, arena_slot) = (elem_ty.clone(), self.arena_slot());
                let buffer = self.ctx.types.is_owner(&elem_ty);
                let kind = TExprKind::NewArray { elem_ty, len, check_non_neg: *check_non_neg, arena_slot };
                Res { val: Val { buffer, ..self.allocated(arena_slot, &ty) }, expr: TExpr { kind, ty, span } }
            }
            TExprKind::MakeSlice { elem_ty, len, check_non_neg, .. } => {
                let len = Box::new(self.operand(len, out)?.expr);
                let (elem_ty, arena_slot) = (elem_ty.clone(), self.arena_slot());
                let kind = TExprKind::MakeSlice { elem_ty, len, check_non_neg: *check_non_neg, arena_slot };
                Res { val: self.allocated(arena_slot, &ty), expr: TExpr { kind, ty, span } }
            }
            TExprKind::ArrayLit { elem_ty, elems, .. } => self.array(elem_ty, elems, expr, out)?,
            TExprKind::NewStruct { .. } => self.new_struct(expr, out)?,
        })
    }

    /// An element, and the value of the buffer that holds it.
    pub(super) fn element_of(&mut self, whole: &TExpr, out: &mut Vec<TStmt>) -> Result<(Res, Val), CompileError> {
        let TExprKind::IndexLoad { base, index, elem_ty, is_slice, check_bounds } = &whole.kind else {
            unreachable!("called for an element");
        };
        let source = base;
        let [base, index] = self.reads([base, index], out)?;
        let val = self.load_element(&base, source, elem_ty, *is_slice, whole.span)?;
        let kind = TExprKind::IndexLoad {
            base: Box::new(base.expr),
            index: Box::new(index.expr),
            elem_ty: elem_ty.clone(),
            is_slice: *is_slice,
            check_bounds: *check_bounds,
        };
        Ok((Res { expr: TExpr { kind, ..whole.clone() }, val }, base.val))
    }

    /// A field. `object` evaluates what `inner_field` finds.
    pub(super) fn field_from(
        &mut self,
        whole: &TExpr,
        out: &mut Vec<TStmt>,
        object: &mut dyn FnMut(&mut Self, &mut Vec<TStmt>) -> Result<Res, CompileError>,
    ) -> Result<Res, CompileError> {
        let TExprKind::FieldLoad { base, offset, field_ty } = &whole.kind else {
            unreachable!("called for a field");
        };
        let object = object(self, out)?;
        let (source, at) = self.inner_field(base, *offset).unwrap_or((base, *offset));
        let val = self.load_field(&object, at, field_ty, whole.span)?;
        let base = Box::new(with_object(base, source, object.expr));
        let kind = TExprKind::FieldLoad { base, offset: *offset, field_ty: field_ty.clone() };
        Ok(Res { expr: TExpr { kind, ..whole.clone() }, val })
    }

    fn explicit_move(&mut self, slot: usize, expr: &TExpr, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        self.check_usable(slot, expr.span)?;
        let load = TExpr { kind: TExprKind::LoadLocal(slot), ..expr.clone() };
        if self.state.slot(slot).is_owned() {
            return self.move_local(slot, &load, expr.span, out);
        }
        let res = self.load_local(slot, &load)?;
        Ok(Res { val: self.copied(res.val, &expr.ty), ..res })
    }

    fn cast(
        &mut self,
        inner: &TExpr,
        from_ty: &Type,
        to_ty: &Type,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        let types = self.ctx.types;
        let mut res = self.expr(inner, out)?;
        // Allocations that own nothing else are all freed the same way.
        let flat = |ty: &Type| {
            matches!(ty, Type::Str | Type::Pointer(_)) && types.released_with(ty).len() == 1
        };
        if !(flat(from_ty) && flat(to_ty)) {
            res = self.keep_temp(res, out);
        }
        let mut val = res.val;
        if !types.tracks(to_ty) {
            val = Val::none();
        } else if !types.tracks(from_ty) {
            val = Val::raw();
        }
        let kind = TExprKind::Cast {
            expr: Box::new(res.expr),
            from_ty: from_ty.clone(),
            to_ty: to_ty.clone(),
        };
        Ok(Res { expr: TExpr { kind, ty: to_ty.clone(), span }, val })
    }

    /// `&&` and `||`: the right side runs only when it decides the result,
    /// together with its setup code and the drops of its temporaries.
    fn short_circuit(
        &mut self,
        op: BinOp,
        lhs: &TExpr,
        rhs: &TExpr,
        whole: &TExpr,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        let lhs = self.operand(lhs, out)?.expr;
        let before = self.state.clone();
        let mut setup = Vec::new();
        self.open_scope(false);
        let rhs = self.condition(rhs, &mut setup)?;
        self.close_scope(&mut setup)?;
        self.join_state(&before);
        let (ty, span) = (Type::Bool, whole.span);
        if setup.is_empty() {
            let kind = TExprKind::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                check_div_zero: false,
            };
            return Ok(Res { expr: TExpr { kind, ty, span }, val: Val::none() });
        }
        let slot = self.slots.add("__qed_both", ty);
        let result = self.slots.load(slot, span);
        out.push(store(slot, lhs));
        setup.push(store(slot, rhs));
        let decides = if op == BinOp::And { result.clone() } else { not(result.clone()) };
        out.push(when(decides, setup, None));
        Ok(Res { expr: result, val: Val::none() })
    }

    /// Every argument is evaluated before the text is written, so a later one
    /// must not release what an earlier one reads.
    fn print(&mut self, newline: bool, stderr: bool, args: &[TExpr], span: Span, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        let args = self.read_all(&args.iter().collect::<Vec<_>>(), out)?;
        let args = args.into_iter().map(|arg| arg.expr).collect();
        let kind = TExprKind::BuiltinPrint { newline, stderr, args };
        Ok(Res { expr: TExpr { kind, ty: Type::Void, span }, val: Val::none() })
    }
}
