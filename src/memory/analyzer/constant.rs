//! Constant arrays. They live in memory that nobody may change or free.
use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::Type;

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
            }
        }
        Ok(())
    }

    pub(super) fn constant_take_error(&self, span: Span) -> CompileError {
        let text = "this may be a constant array, and nobody can own it";
        self.error("E0320", span, text.into(), "give a copy: `NAME[..]`".into())
    }
}
