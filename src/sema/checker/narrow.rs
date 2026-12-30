//! Arithmetic of the numbers other than `int`, `u8` and `float`.
//!
//! `a + b` of two `i32` becomes `(a as int + b as int) as i32`, and `f32` goes
//! through `float` in the same way. Two roundings give the same result as one
//! here, since a `float` has more than twice the digits. So the prover and the
//! backends know these types only in casts, comparisons, memory and calls.
//! `u64` computes for itself, see `sema/unsigned.rs`.
use crate::diagnostics::Span;
use crate::sema::ir::*;
use crate::syntax::ast::{BinOp, Narrow, Type, UnaryOp};

/// The type that computes for `ty`.
fn wide(ty: &Type) -> Option<Type> {
    match ty {
        Type::Narrow(n) if *n != Narrow::U64 => Some(Type::Int),
        Type::F32 => Some(Type::Float),
        _ => None,
    }
}

/// A checked arithmetic operation; both operands have the type of the result.
pub(super) fn arith(op: BinOp, lhs: TExpr, rhs: TExpr, span: Span) -> TExpr {
    let ty = lhs.ty.clone();
    let make = |lhs, rhs, ty| TExpr {
        kind: TExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), check_div_zero: false },
        ty,
        span,
    };
    match wide(&ty) {
        Some(wide) => convert(make(convert(lhs, &wide), convert(rhs, &wide), wide), &ty),
        None => make(lhs, rhs, ty),
    }
}

/// `-x` or `~x`.
pub(super) fn unary(op: UnaryOp, value: TExpr, span: Span) -> TExpr {
    let ty = value.ty.clone();
    match (&ty, op) {
        // The same as `~`, but the prover sees that it stays in the range.
        (Type::Narrow(n), UnaryOp::BitNot) if !n.is_signed() && *n != Narrow::U64 => {
            let all = TExpr { kind: TExprKind::IntLit(n.max() as i64), ty: ty.clone(), span };
            arith(BinOp::Sub, all, value, span)
        }
        _ => {
            let wide = wide(&ty).unwrap_or_else(|| ty.clone());
            let kind = TExprKind::Unary { op, expr: Box::new(convert(value, &wide)) };
            convert(TExpr { kind, ty: wide, span }, &ty)
        }
    }
}

/// A checked cast between numbers, or from `bool` or an enum to a number. What
/// is left for the backends goes from or to a 64-bit type, except that any
/// integer becomes an `f32` in one step: through `float` it would round twice.
/// A `u64` goes directly from and to `int`, `float` and `f32`: the numbers from
/// 2^63 on would not survive a step between them.
pub(super) fn convert(value: TExpr, to: &Type) -> TExpr {
    if value.ty == *to {
        return value;
    }
    let from = value.ty.clone();
    let span = value.span;
    let step = |value: TExpr, to: &Type| TExpr {
        kind: TExprKind::Cast { from_ty: value.ty.clone(), to_ty: to.clone(), expr: Box::new(value) },
        ty: to.clone(),
        span,
    };
    match (&value.kind, &from, to) {
        (TExprKind::IntLit(n), Type::Narrow(_), Type::Int) => {
            TExpr { kind: TExprKind::IntLit(*n), ty: Type::Int, span }
        }
        (TExprKind::IntLit(n), Type::Int, _) if to.is_u64() => {
            TExpr { kind: TExprKind::IntLit(*n), ty: to.clone(), span }
        }
        (TExprKind::FloatLit(x), Type::F32, Type::Float) => {
            TExpr { kind: TExprKind::FloatLit(*x), ty: Type::Float, span }
        }
        (_, Type::F32, _) if *to != Type::Float => convert(step(value, &Type::Float), to),
        (_, Type::Float, _) if to.is_u64() => step(value, to),
        (_, _, Type::Float) if from.is_u64() => step(value, to),
        (_, _, Type::Narrow(_)) if from != Type::Int => step(convert(value, &Type::Int), to),
        (_, Type::Narrow(_), _) if !matches!(to, Type::Int | Type::F32) => convert(step(value, &Type::Int), to),
        _ => step(value, to),
    }
}

/// An `extern fn` that returns `i32` gives an `int`, unless an `i32` is wanted.
pub(super) fn returned_i32(value: &TExpr) -> bool {
    matches!(value.kind, TExprKind::Call { ret_is_i32: true, .. }) && value.ty == Type::Int
}

pub(super) const I32: Type = Type::Narrow(Narrow::I32);
