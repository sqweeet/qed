//! A number that is written out takes the type of the place it is used in:
//! `byte == '\n'`, `bytes[0] = 65`, `x * 2` with a float `x`. Nothing is
//! converted while the program runs, so values of other types still need `as`.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::*;
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::narrow::{convert, returned_i32, I32};
use super::FnChecker;

/// The whole numbers up to here are exact in a `float` and in an `f32`.
const EXACT: u64 = 1 << 53;
const EXACT_F32: u64 = 1 << 24;

impl FnChecker<'_> {
    /// Gives an integer literal the type `want`, if it can have it.
    pub(super) fn fit_literal(&self, value: &mut TExpr, want: &Type) -> Result<(), CompileError> {
        if value.ty == *want || !matches!(value.ty, Type::Int | Type::Float) {
            return Ok(());
        }
        if *want == I32 && returned_i32(value) {
            let kind = std::mem::replace(&mut value.kind, TExprKind::NullLit);
            *value = convert(TExpr { kind, ty: Type::Int, span: value.span }, want);
            return Ok(());
        }
        let kind = match want {
            Type::Narrow(_) => match self.whole(value, want.is_u64()) {
                Some(n) => TExprKind::IntLit(fit_whole(n, want).map_err(|text| self.unfit(value.span, text, want))?),
                None => return Ok(()),
            },
            Type::U8 => match value.kind {
                TExprKind::IntLit(n) => {
                    TExprKind::IntLit(fit_whole(n.into(), want).map_err(|text| self.unfit(value.span, text, want))?)
                }
                _ => return Ok(()),
            },
            Type::F32 => match (self.whole(value, false), real(value)) {
                (Some(n), _) if n.unsigned_abs() <= EXACT_F32.into() => TExprKind::FloatLit(n as f64),
                (_, Some(x)) => TExprKind::FloatLit(fit_f32(x).map_err(|text| self.unfit(value.span, text, want))?),
                _ => return Ok(()),
            },
            Type::Float if value.ty == Type::Int => match &mut value.kind {
                TExprKind::IntLit(n) if n.unsigned_abs() <= EXACT => TExprKind::FloatLit(*n as f64),
                TExprKind::Unary { op: UnaryOp::Neg, expr } => {
                    self.fit_literal(expr, want)?;
                    if expr.ty == Type::Float {
                        value.ty = Type::Float;
                    }
                    return Ok(());
                }
                _ => return Ok(()),
            },
            _ => return Ok(()),
        };
        value.kind = kind;
        value.ty = want.clone();
        Ok(())
    }

    fn unfit(&self, span: Span, text: String, want: &Type) -> CompileError {
        self.err("E0301", span, text).with_hint(range_hint(want))
    }

    /// The operands of `a + b` or `a < b`.
    pub(super) fn fit_operands(&self, lhs: &mut TExpr, rhs: &mut TExpr) -> Result<(), CompileError> {
        self.fit_literal(lhs, &rhs.ty)?;
        self.fit_literal(rhs, &lhs.ty)
    }

    /// The value of whole numbers and operators between them, if it is exact.
    fn whole(&self, value: &TExpr, unsigned: bool) -> Option<i128> {
        let result = match &value.kind {
            _ if value.ty != Type::Int => return None,
            // `0xFFFFFFFFFFFFFFFF` is -1 as an `int`. A decimal number is never
            // negative, and a constant has its name here.
            TExprKind::IntLit(n) if unsigned && *n < 0 => {
                let text = self.module.source.get(value.span.start..).unwrap_or_default().as_bytes();
                let is_bits = matches!(text, [b'0', b'x' | b'X' | b'b' | b'B', ..]);
                if is_bits { i128::from(*n as u64) } else { i128::from(*n) }
            }
            TExprKind::IntLit(n) => i128::from(*n),
            TExprKind::Unary { op: UnaryOp::Neg, expr } => -self.whole(expr, unsigned)?,
            TExprKind::Unary { op: UnaryOp::BitNot, expr } => !self.whole(expr, unsigned)?,
            TExprKind::Binary { op, lhs, rhs, .. } => {
                fold_whole(*op, self.whole(lhs, unsigned)?, self.whole(rhs, unsigned)?)?
            }
            _ => return None,
        };
        in_64_bits(result, unsigned)
    }
}

pub(crate) fn in_64_bits(n: i128, unsigned: bool) -> Option<i128> {
    let max = if unsigned { u64::MAX.into() } else { i64::MAX.into() };
    (i64::MIN.into()..=max).contains(&n).then_some(n)
}

/// An operator between two numbers that take up to 64 bits.
pub(crate) fn fold_whole(op: BinOp, a: i128, b: i128) -> Option<i128> {
    match op {
        BinOp::Add => Some(a + b),
        BinOp::Sub => Some(a - b),
        BinOp::Mul => a.checked_mul(b),
        BinOp::Div => a.checked_div(b),
        BinOp::Mod => a.checked_rem(b),
        BinOp::BitAnd => Some(a & b),
        BinOp::BitOr => Some(a | b),
        BinOp::BitXor => Some(a ^ b),
        BinOp::Shl if (0..64).contains(&b) => a.checked_mul(1 << b),
        BinOp::Shr if (0..64).contains(&b) => Some(a >> b),
        _ => None,
    }
}

/// The bits of `n` in the integer type, or what is wrong.
pub(crate) fn fit_whole(n: i128, want: &Type) -> Result<i64, String> {
    match want.int_range() {
        Some((min, max)) if n < min || n > max => Err(format!("{n} does not fit in '{want}'")),
        _ => Ok(n as i64),
    }
}

pub(crate) fn fit_f32(x: f64) -> Result<f64, String> {
    let short = x as f32;
    if short.is_infinite() && x.is_finite() {
        return Err(format!("{x:e} does not fit in 'f32'"));
    }
    Ok(f64::from(short))
}

pub(crate) fn range_hint(want: &Type) -> String {
    match want {
        Type::F32 => "an 'f32' holds up to about 3.4e38".to_string(),
        Type::U8 => "a 'u8' holds 0 to 255; `as u8` keeps the lowest 8 bits".to_string(),
        _ => {
            let (min, max) = want.int_range().unwrap_or((i64::MIN.into(), i64::MAX.into()));
            let bits = want.elem_size_bytes() * 8;
            let article = if matches!(want, Type::Narrow(n) if n.name().starts_with('u')) { "a" } else { "an" };
            format!("{article} '{want}' holds {min} to {max}; `as {want}` keeps the lowest {bits} bits")
        }
    }
}

/// The value of numbers with a point and operators between them.
fn real(value: &TExpr) -> Option<f64> {
    match &value.kind {
        _ if value.ty != Type::Float => None,
        TExprKind::FloatLit(x) => Some(*x),
        TExprKind::Unary { op: UnaryOp::Neg, expr } => Some(-real(expr)?),
        TExprKind::Binary { op, lhs, rhs, .. } => {
            let (a, b) = (real(lhs)?, real(rhs)?);
            match op {
                BinOp::Add => Some(a + b),
                BinOp::Sub => Some(a - b),
                BinOp::Mul => Some(a * b),
                BinOp::Div => Some(a / b),
                _ => None,
            }
        }
        _ => None,
    }
}
