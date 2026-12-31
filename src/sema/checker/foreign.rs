//! Arguments that only `extern fn` calls accept.
use crate::diagnostics::CompileError;
use crate::sema::externs::is_narrow;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{Expr, Type};

use super::FnChecker;

impl FnChecker<'_> {
    /// C leaves the upper bits of narrow callback parameters undefined. The
    /// compiler clears them in an adapter, which it can only build for a
    /// function it knows.
    pub(super) fn check_callback(&self, declared: &Type, arg: &TExpr) -> Result<(), CompileError> {
        let Type::Fn { params, .. } = declared else { return Ok(()) };
        if !params.iter().any(|ty| is_narrow(ty, self.struct_layouts)) || matches!(arg.kind, TExprKind::FuncRef { .. } | TExprKind::NullLit) {
            return Ok(());
        }
        Err(self
            .err("E0301", arg.span, "a callback with enum, i32, u8, bool or other narrow parameters must be a function name")
            .with_hint("pass the function itself instead of a variable that holds it"))
    }

    /// Checks an argument that matches the `...` of a C function.
    pub(super) fn check_variadic_arg(&mut self, a: &Expr) -> Result<TExpr, CompileError> {
        let mut arg = self.check_expr(a)?;
        let passes = match &arg.ty {
            Type::Null => {
                arg.ty = Type::Ptr;
                true
            }
            Type::Int | Type::U8 | Type::Narrow(_) | Type::Bool | Type::Float | Type::F32 | Type::Str | Type::Ptr | Type::Fn { .. } => true,
            Type::Pointer(_) => true,
            ty @ Type::Enum(_, _) => !ty.is_data_enum_with(self.struct_layouts),
            _ => false,
        };
        if let Type::Fn { params, .. } = &arg.ty {
            let is_c = |ty: &Type| ty.struct_layout(self.struct_layouts).is_some_and(|l| l.c_align.is_some());
            let unknown = |ty: &&Type| match ty {
                Type::Slice(_) | Type::Fn { .. } => true,
                _ => ty.is_value_aggregate(self.struct_layouts) && !is_c(ty),
            };
            if let Some(ty) = params.iter().find(unknown) {
                return Err(self.err("E0301", a.span, format!("C cannot pass a '{ty}' to this function")).with_hint(
                    "a function behind `...` takes what a callback can: numbers, `str`, `ptr`, `*T` and `extern struct`s",
                ));
            }
        }
        if passes {
            self.check_callback(&arg.ty, &arg)?;
            return Ok(arg);
        }
        Err(self
            .err("E0301", a.span, format!("'{}' cannot be passed through '...'", arg.ty))
            .with_hint("pass a number, a string or a pointer such as `items.ptr`"))
    }
}
