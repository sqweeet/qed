//! A number that is written out takes the type of the place it is used in:
//! `byte == '\n'`, `bytes[0] = 65`, `x * 2` with a float `x`. Nothing is
//! converted while the program runs, so values of other types still need `as`.
use crate::diagnostics::CompileError;
use crate::sema::ir::*;
use crate::syntax::ast::{Type, UnaryOp};

use super::FnChecker;

/// Every whole number up to here is an exact `float`.
const EXACT: u64 = 1 << 53;

impl FnChecker<'_> {
    /// Gives an integer literal the type `want`, if it can have it.
    pub(super) fn fit_literal(&self, value: &mut TExpr, want: &Type) -> Result<(), CompileError> {
        if value.ty != Type::Int || !matches!(want, Type::U8 | Type::Float) {
            return Ok(());
        }
        match (&mut value.kind, want) {
            (TExprKind::IntLit(n), Type::U8) => {
                if !(0..=255).contains(n) {
                    return Err(self
                        .err("E0301", value.span, format!("{n} does not fit in 'u8'"))
                        .with_hint("a 'u8' holds 0 to 255; `as u8` keeps the lowest 8 bits"));
                }
            }
            (TExprKind::IntLit(n), _) if n.unsigned_abs() <= EXACT => {
                value.kind = TExprKind::FloatLit(*n as f64);
            }
            (TExprKind::Unary { op: UnaryOp::Neg, expr }, Type::Float) => {
                self.fit_literal(expr, want)?;
                if expr.ty != Type::Float {
                    return Ok(());
                }
            }
            _ => return Ok(()),
        }
        value.ty = want.clone();
        Ok(())
    }

    /// The operands of `a + b` or `a < b`.
    pub(super) fn fit_operands(&self, lhs: &mut TExpr, rhs: &mut TExpr) -> Result<(), CompileError> {
        self.fit_literal(lhs, &rhs.ty)?;
        self.fit_literal(rhs, &lhs.ty)
    }
}
