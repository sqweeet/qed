//! Methods of `str`: the functions of `std.str` that take the text first.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind};
use crate::sema::FuncSig;
use crate::syntax::ast::Expr;
use crate::syntax::loader::Library;

use super::typecall::call;
use super::FnChecker;

const METHODS: [&str; 27] = [
    "bytes", "compare", "contains", "count", "ends_with", "equals", "find", "find_from", "is_empty", "lines", "lower",
    "parse_float", "parse_int", "parse_u64", "repeat", "replace", "rfind", "slice", "split", "starts_with", "to_float",
    "to_int", "trim", "trim_end", "trim_start", "upper", "words",
];

impl<'a> FnChecker<'a> {
    pub(super) fn check_text_method(
        &mut self,
        text: TExpr,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        if !METHODS.contains(&name) {
            return Err(self
                .err("E0317", span, format!("type 'str' has no method '{name}'"))
                .with_hint(format!("its methods: {}", METHODS.join(", "))));
        }
        let sig = self.text_function(name, span)?;
        let args = self.check_args(&format!("str.{name}"), sig, Some(text), args, span)?;
        Ok(call(sig, args, span))
    }

    /// `text[index]`: one byte.
    pub(super) fn check_text_index(&self, text: TExpr, index: TExpr, span: Span) -> Result<TExpr, CompileError> {
        let mut byte = call(self.text_function("at", span)?, vec![text, index], span);
        if let TExprKind::Call { by_index, .. } = &mut byte.kind {
            *by_index = true;
        }
        Ok(byte)
    }

    fn text_function(&self, name: &str, span: Span) -> Result<&'a FuncSig, CompileError> {
        let module = self.library(Library::Text, &format!("str.{name}"), span)?;
        let sigs = self.sigs;
        let missing = || self.err("E0317", span, format!("std.str has no function '{name}'"));
        sigs[module].get(name).ok_or_else(missing)
    }

    /// The module that has the functions for these methods.
    pub(super) fn library(&self, library: Library, method: &str, span: Span) -> Result<usize, CompileError> {
        self.generics.library[library as usize].ok_or_else(|| {
            // The program is checked again together with the module.
            self.generics.wanted_library.borrow_mut().insert(library);
            self.err("E0317", span, format!("'{method}' needs the standard library, which was not found"))
                .with_hint("set QED_STD_PATH to the `std` directory")
        })
    }
}
