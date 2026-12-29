//! The address of a struct that is stored by value. A method gets it as `self`
//! and may return or store it, so it is borrowed from the place it points into.

use crate::diagnostics::CompileError;
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::value::{Loan, Reach, Root};
use super::{Analyzer, Res};

impl Analyzer<'_> {
    /// Evaluates a struct for a call that takes its address.
    pub(super) fn address(&mut self, expr: &TExpr, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        let (mut res, loans) = self.located(expr, out)?;
        loans.into_iter().for_each(|loan| res.val.add_loan(loan));
        Ok(res)
    }

    /// The value of a struct, and what its address is borrowed from.
    fn located(&mut self, expr: &TExpr, out: &mut Vec<TStmt>) -> Result<(Res, Vec<Loan>), CompileError> {
        match &expr.kind {
            TExprKind::LoadLocal(slot) => {
                let res = self.expr(expr, out)?;
                Ok((res, vec![self.frame_loan(*slot, &expr.ty)]))
            }
            TExprKind::FieldLoad { base, offset, .. } => {
                let source = self.inner_field(base, *offset).map_or(&**base, |(source, _)| source);
                let mut loans = Vec::new();
                let res = self.field_from(expr, out, &mut |this, out| {
                    if source.ty.is_value_struct() {
                        let (object, found) = this.located(source, out)?;
                        loans = found;
                        return Ok(object);
                    }
                    let object = this.operand(source, out)?;
                    loans = object.val.loans.iter().map(inside).collect();
                    Ok(object)
                })?;
                Ok((res, loans))
            }
            TExprKind::IndexLoad { .. } => {
                let (res, buffer) = self.element_of(expr, out)?;
                Ok((res, buffer.loans.iter().map(inside).collect()))
            }
            _ => {
                // The result of a call or a literal gets a place of its own.
                let res = self.expr(expr, out)?;
                let place = self.spill(res.expr, out);
                let slot = self.slots.types.len() - 1;
                self.declare(slot);
                self.state.set(slot, res.val.clone());
                Ok((Res { expr: place, val: res.val }, vec![self.frame_loan(slot, &expr.ty)]))
            }
        }
    }

    fn frame_loan(&self, slot: usize, ty: &Type) -> Loan {
        let pointer = Type::Pointer(Box::new(ty.clone()));
        Loan::new(Root::Slot(slot), Reach::Whole, self.ctx.types.id(&pointer), None)
    }
}

/// A place in the middle of the memory that `loan` describes.
fn inside(loan: &Loan) -> Loan {
    if loan.reach == Reach::Whole { Loan { reach: Reach::Inside, field: None, ..*loan } } else { *loan }
}
