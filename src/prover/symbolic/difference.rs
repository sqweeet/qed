//! Compare a potentially wrapping subtraction without treating its
//! mathematical sign as the sign of its machine result.

use crate::prover::linear::{lin_eq_zero, lin_neq_zero, Form, LinExpr, LinIneq};
use crate::syntax::ast::BinOp;

use super::{FnVerifier, SymVal};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::prover) enum MachineInt {
    I64,
    U8,
}

impl MachineInt {
    pub(super) fn bounds(self) -> (i128, i128) {
        match self {
            Self::I64 => (i64::MIN as i128, i64::MAX as i128),
            Self::U8 => (0, u8::MAX as i128),
        }
    }

    pub(super) fn wrap(self, value: i128) -> i128 {
        match self {
            Self::I64 => value as i64 as i128,
            Self::U8 => value as u8 as i128,
        }
    }
}

impl FnVerifier<'_> {
    pub(super) fn compare_difference(
        &self,
        op: BinOp,
        raw: &LinExpr,
        width: MachineInt,
        other: &LinExpr,
        reversed: bool,
    ) -> SymVal {
        // The absolute difference of two machine integers is strictly
        // less than the modulus. Only a zero difference wraps to zero.
        if other.as_const() == Some(0) {
            match op {
                BinOp::Eq => return SymVal::Bool(lin_eq_zero(raw)),
                BinOp::Neq => return SymVal::Bool(lin_neq_zero(raw)),
                _ => {}
            }
        }

        let compare = |offset| {
            let Some(value) = raw.add(&LinExpr::constant(offset)) else {
                return Form::Opaque;
            };
            let a = SymVal::Lin(value);
            let b = SymVal::Lin(other.clone());
            let result = if reversed {
                self.combine_binary(op, b, a)
            } else {
                self.combine_binary(op, a, b)
            };
            match result {
                SymVal::Bool(f) => f,
                _ => Form::Opaque,
            }
        };

        // The three disjoint cases cover every possible difference.
        let (min, max) = width.bounds();
        let modulus = max - min + 1;
        let Some(low) = raw.sub(&LinExpr::constant(min - 1)) else {
            return SymVal::Opaque;
        };
        let Some(high) = LinExpr::constant(max + 1).sub(raw) else {
            return SymVal::Opaque;
        };
        let under = Form::Le(LinIneq { expr: low });
        let over = Form::Le(LinIneq { expr: high });
        let and = |a, b| Form::And(Box::new(a), Box::new(b));
        let or = |a, b| Form::Or(Box::new(a), Box::new(b));
        let fits = and(under.negate(), over.negate());
        SymVal::Bool(or(
            and(fits, compare(0)),
            or(and(under, compare(modulus)), and(over, compare(-modulus))),
        ))
    }
}
