//! Expressions. Each one becomes setup statements and an expression to
//! evaluate after them, together with what is known about its value.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::super::build::{int, not, store, when};
use super::super::value::Val;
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
            TExprKind::IntLit(_)
            | TExprKind::EncodedInt(_)
            | TExprKind::FloatLit(_)
            | TExprKind::BoolLit(_)
            | TExprKind::NullLit
            | TExprKind::FuncRef { .. } => Res { expr: expr.clone(), val: Val::none() },
            TExprKind::LoadLocal(slot) => self.load_local(*slot, expr)?,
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
            TExprKind::BuiltinPrint { newline, args } => self.print(*newline, args, expr, out)?,
            TExprKind::BuiltinFree { ptr_expr, .. } => {
                self.free(ptr_expr, span, out)?;
                Res { expr: int(0, span), val: Val::none() }
            }
            TExprKind::IndexLoad { base, index, elem_ty, is_slice, check_bounds } => {
                let [base, index] = self.reads([base, index], out)?;
                let val = self.load_element(&base, elem_ty, *is_slice, span)?;
                let kind = TExprKind::IndexLoad {
                    base: Box::new(base.expr),
                    index: Box::new(index.expr),
                    elem_ty: elem_ty.clone(),
                    is_slice: *is_slice,
                    check_bounds: *check_bounds,
                };
                Res { expr: TExpr { kind, ty, span }, val }
            }
            TExprKind::FieldLoad { base, offset, field_ty } => {
                let (source, at) = self.inner_field(base, *offset).unwrap_or((base, *offset));
                let object = self.operand(source, out)?;
                let val = self.load_field(&object, at, field_ty, span)?;
                let kind = TExprKind::FieldLoad {
                    base: Box::new(with_object(base, source, object.expr)),
                    offset: *offset,
                    field_ty: field_ty.clone(),
                };
                Res { expr: TExpr { kind, ty, span }, val }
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
                let kind = TExprKind::SlicePtr { slice: Box::new(slice.expr) };
                Res { expr: TExpr { kind, ty, span }, val: slice.val }
            }
            TExprKind::StrBuild { parts, .. } => {
                let parts: Vec<&TExpr> = parts.iter().collect();
                let parts = self.read_all(&parts, out)?;
                let arena_slot = self.arena_slot();
                let parts = parts.into_iter().map(|p| p.expr).collect();
                let kind = TExprKind::StrBuild { parts, arena_slot };
                Res { val: self.allocated(arena_slot, &ty), expr: TExpr { kind, ty, span } }
            }
            TExprKind::NewArray { elem_ty, len, check_non_neg, .. } => {
                let len = Box::new(self.operand(len, out)?.expr);
                let (elem_ty, arena_slot) = (elem_ty.clone(), self.arena_slot());
                let kind = TExprKind::NewArray { elem_ty, len, check_non_neg: *check_non_neg, arena_slot };
                Res { val: self.allocated(arena_slot, &ty), expr: TExpr { kind, ty, span } }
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

    fn explicit_move(&mut self, slot: usize, expr: &TExpr, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        self.check_usable(slot, expr.span)?;
        let load = TExpr { kind: TExprKind::LoadLocal(slot), ..expr.clone() };
        if self.state.slot(slot).is_owned() {
            return self.move_local(slot, &load, expr.span, out);
        }
        self.load_local(slot, &load)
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
        let slot = self.slots.add("__both", ty);
        let result = self.slots.load(slot, span);
        out.push(store(slot, lhs));
        setup.push(store(slot, rhs));
        let decides = if op == BinOp::And { result.clone() } else { not(result.clone()) };
        out.push(when(decides, setup, None));
        Ok(Res { expr: result, val: Val::none() })
    }

    /// Prints every argument right after evaluating it. When an argument needs
    /// setup code, the ones before it are printed first.
    fn print(
        &mut self,
        newline: bool,
        args: &[TExpr],
        whole: &TExpr,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        let span = whole.span;
        let print = |newline, args| TExpr {
            kind: TExprKind::BuiltinPrint { newline, args },
            ty: Type::Void,
            span,
        };
        let mut ready: Vec<TExpr> = Vec::with_capacity(args.len());
        for arg in args {
            let mut setup = Vec::new();
            let value = self.operand(arg, &mut setup)?.expr;
            if !setup.is_empty() && !ready.is_empty() {
                // The empty last argument prints the separating space.
                ready.push(TExpr { kind: TExprKind::StrLit(String::new()), ty: Type::Str, span });
                out.push(TStmt::Expr(print(false, std::mem::take(&mut ready))));
            }
            out.append(&mut setup);
            ready.push(value);
        }
        Ok(Res { expr: print(newline, ready), val: Val::none() })
    }

}
