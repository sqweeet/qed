//! Methods of `str`: the functions of `std.str` that take the text first.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::TExpr;
use crate::syntax::ast::Expr;

use super::typecall::call;
use super::FnChecker;

const METHODS: [&str; 25] = [
    "compare", "contains", "count", "ends_with", "equals", "find", "find_from", "is_empty", "lines", "lower",
    "parse_float", "parse_int", "repeat", "replace", "rfind", "slice", "split", "starts_with", "to_float", "to_int",
    "trim", "trim_end", "trim_start", "upper", "words",
];

impl FnChecker<'_> {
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
        let Some(module) = self.generics.text else {
            // The program is checked again together with the module.
            self.generics.wants_text.set(true);
            return Err(self
                .err("E0317", span, format!("'str.{name}' needs the standard library, which was not found"))
                .with_hint("set QED_STD_PATH to the `std` directory"));
        };
        let Some(sig) = self.sigs[module].get(name) else {
            return Err(self.err("E0317", span, format!("std.str has no function '{name}'")));
        };
        let args = self.check_args(&format!("str.{name}"), sig, Some(text), args, span)?;
        Ok(call(sig, args, span))
    }
}
