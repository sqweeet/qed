//! Arguments of direct calls: their number, their types and default values.
use crate::diagnostics::{CompileError, Span};
use crate::sema::defaults::at_call;
use crate::sema::ir::*;
use crate::sema::FuncSig;
use crate::syntax::ast::{Expr, Type};

use super::narrow::{convert, I32};
use super::FnChecker;

impl FnChecker<'_> {
    /// Checks the arguments of `name`. A method has its object in `object`.
    pub(super) fn check_args(
        &mut self,
        name: &str,
        sig: &FuncSig,
        object: Option<TExpr>,
        args: &[Expr],
        span: Span,
    ) -> Result<Vec<TExpr>, CompileError> {
        let params = &sig.params[object.is_some() as usize..];
        let what = if object.is_some() { "method" } else { "function" };
        let defaults = sig.defaults.get().map_or(&[][..], Vec::as_slice);
        let place = sig.has_place as usize;
        let (most, optional) = (params.len() - place, defaults.len() - place);
        self.check_arg_count(&format!("{what} '{name}'"), args.len(), most, optional, sig.variadic, span)?;
        let mut values: Vec<TExpr> = object.into_iter().collect();
        for (i, (arg, (_, declared))) in args.iter().zip(params).enumerate() {
            let expected = sig.value_type(declared);
            let mut value = self.check_expr_expected(arg, Some(&expected))?;
            if sig.is_extern && *declared == I32 && value.ty == I32 {
                value = convert(value, &Type::Int);
            }
            if sig.is_extern && matches!(value.kind, TExprKind::FuncRef { .. }) && serves(declared, &value.ty) {
                value.ty = expected.clone();
            }
            let no_callback = sig.is_extern && value.ty == Type::Null && matches!(expected, Type::Fn { .. });
            if !no_callback && !self.types_compatible(&expected, &value.ty) {
                let message = format!("argument {} of '{name}' expects '{expected}', found '{}'", i + 1, value.ty);
                let error = self.err("E0301", arg.span, message);
                return Err(match self.mismatch_hint(&expected, &value.ty) {
                    Some(hint) => error.with_hint(hint),
                    None => error,
                });
            }
            if sig.is_extern {
                self.check_callback(declared, &value)?;
            }
            if value.ty == Type::Null {
                value.ty = expected;
            }
            let owned = sig.param_owned.get(values.len()).copied().unwrap_or(false);
            if !owned {
                self.lend_to_interface(&mut value);
            }
            values.push(value);
        }
        let left_out = params.len().saturating_sub(args.len());
        values.extend(defaults[defaults.len() - left_out..].iter().map(|value| at_call(value, span)));
        values.iter_mut().rev().take(left_out).for_each(|value| self.fill_caller(value));
        if args.len() > 100 {
            return Err(self.err("E0306", span, format!("'{name}' cannot take more than 100 arguments")));
        }
        for arg in args.iter().skip(params.len()) {
            values.push(self.check_variadic_arg(arg)?);
        }
        Ok(values)
    }

    pub(super) fn check_arg_count(
        &self,
        what: &str,
        got: usize,
        params: usize,
        defaults: usize,
        variadic: bool,
        span: Span,
    ) -> Result<(), CompileError> {
        let least = params - defaults;
        if got >= least && (got <= params || variadic) {
            return Ok(());
        }
        let wanted = match (variadic, defaults) {
            (true, _) => format!("at least {params}"),
            (_, 0) => params.to_string(),
            _ => format!("{least} to {params}"),
        };
        Err(self.err("E0318", span, format!("{what} expects {wanted} argument(s), got {got}")))
    }
}

/// Can C call a function of the type `actual` as `declared`? For an `i32` of C
/// it may use `int` as well as `i32`.
fn serves(declared: &Type, actual: &Type) -> bool {
    let same = |c: &Type, qed: &Type| c == qed || *c == I32 && *qed == Type::Int;
    match (declared, actual) {
        (Type::Fn { params, ret }, Type::Fn { params: given, ret: gives }) => {
            params.len() == given.len() && params.iter().zip(given).all(|(c, qed)| same(c, qed)) && same(ret, gives)
        }
        _ => false,
    }
}
