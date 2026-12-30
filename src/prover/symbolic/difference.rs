//! Compare a potentially wrapping subtraction without treating its
//! mathematical sign as the sign of its machine result.

use crate::prover::linear::{Form, LinExpr};
use crate::syntax::ast::{BinOp, Narrow, Type};

use super::arith::linear_comparison;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum MachineInt {
    I64,
    U8,
    Narrow(Narrow),
}

impl MachineInt {
    pub(super) const U64: Self = Self::Narrow(Narrow::U64);

    /// The range of a type; 64 bits for an enum and all that is not a number.
    pub(super) fn of(ty: &Type) -> Self {
        match ty {
            Type::U8 => Self::U8,
            Type::Narrow(n) => Self::Narrow(*n),
            _ => Self::I64,
        }
    }

    pub(super) fn bounds(self) -> (i128, i128) {
        match self {
            Self::I64 => (i64::MIN as i128, i64::MAX as i128),
            Self::U8 => (0, u8::MAX as i128),
            Self::Narrow(n) => (n.min(), n.max()),
        }
    }

    pub(super) fn wrap(self, value: i128) -> i128 {
        match self {
            Self::I64 => value as i64 as i128,
            Self::U8 => value as u8 as i128,
            Self::Narrow(n) => Type::Narrow(n).number(n.wrap(value as i64)),
        }
    }
}

pub(super) fn compare_difference(
    op: BinOp,
    raw: &LinExpr,
    width: MachineInt,
    other: &LinExpr,
    reversed: bool,
) -> Form {
    // The absolute difference of two machine integers is strictly
    // less than the modulus. Only a zero difference wraps to zero.
    if other.as_const() == Some(0) {
        match op {
            BinOp::Eq => return Form::eq(raw, other),
            BinOp::Neq => return Form::ne(raw, other),
            _ => {}
        }
    }

    let compare = |offset| match raw.offset(offset) {
        Some(value) if reversed => linear_comparison(op, other, &value),
        Some(value) => linear_comparison(op, &value, other),
        None => Form::Opaque,
    };

    // The three disjoint cases cover every possible difference.
    let (min, max) = width.bounds();
    let modulus = max - min + 1;
    let under = Form::lt(raw, &LinExpr::constant(min));
    let over = Form::lt(&LinExpr::constant(max), raw);
    let (and, or) = (Form::and, Form::or);
    let fits = and(under.negate(), over.negate());
    or(
        and(fits, compare(0)),
        or(and(under, compare(modulus)), and(over, compare(-modulus))),
    )
}
