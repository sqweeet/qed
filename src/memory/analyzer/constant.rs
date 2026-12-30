//! Constant arrays. They live in memory that nobody may change or free.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::super::summary::Summary;
use super::super::value::{Root, Val};
use super::Analyzer;

impl Analyzer<'_> {
    /// An element of the slice gets a new value, here or in a function that
    /// the slice is passed to.
    pub(super) fn note_write(&mut self, slice: &Val, ty: &Type, span: Span) -> Result<(), CompileError> {
        if slice.literal && *ty != Type::Str {
            let text = "this may be a constant array, and its elements cannot change";
            return Err(self.error("E0320", span, text.into(), "change a copy: `let copy = NAME[..];`".into()));
        }
        for loan in &slice.loans {
            if let Root::Param(index) = loan.root {
                self.summary.params[index].writes = true;
                self.summary.params[index].writes_behind.insert(loan.field);
            }
        }
        Ok(())
    }

    /// A closure is made. What its body does to a capture happens to `given`,
    /// the slice in the field at `offset`.
    pub(super) fn note_capture(
        &mut self, env: &str, offset: usize, given: &Val, source: &TExpr,
    ) -> Result<(), CompileError> {
        for body in self.ctx.bodies.of(env) {
            let Some(effect) = self.summaries.get(body).and_then(|s| s.params.first()) else { continue };
            let writes = effect.writes_behind.iter().any(|field| field.is_none_or(|field| field == offset));
            if effect.raw {
                self.note_raw(given);
            }
            if writes {
                self.note_write(given, &source.ty, source.span)?;
            }
        }
        Ok(())
    }

    /// From now on nobody knows what is written to these elements.
    pub(super) fn note_raw(&mut self, slice: &Val) {
        let held = slice.held.iter().filter_map(|entry| entry.loan.as_ref());
        for loan in slice.loans.iter().chain(held) {
            if let Root::Param(index) = loan.root {
                self.summary.params[index].raw = true;
            }
        }
    }

    /// The arguments with array literals that the callee only reads in static
    /// memory. `--safe` keeps them all in the code, where strings are encrypted.
    pub(super) fn fixed_args(&self, args: &[TExpr], callee: Option<&Summary>) -> Option<Vec<TExpr>> {
        let callee = callee.filter(|_| !self.ctx.zeroize)?;
        let mut fixed = None;
        for (index, arg) in args.iter().enumerate().filter(|(index, _)| callee.only_reads(*index)) {
            if let Some(address) = self.ctx.literals.borrow_mut().address(arg) {
                fixed.get_or_insert_with(|| args.to_vec())[index] = address;
            }
        }
        fixed
    }

    pub(super) fn constant_take_error(&self, span: Span) -> CompileError {
        let text = "this may be a constant array, and nobody can own it";
        self.error("E0320", span, text.into(), "give a copy: `NAME[..]`".into())
    }
}
