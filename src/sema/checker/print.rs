//! print, println and format strings.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{Expr, FmtPart, FmtSpec, Type};

use super::FnChecker;

impl FnChecker<'_> {
    /// `(newline, stderr)` if `name` is a builtin here. The stderr pair came
    /// later, so a function of the program with the same name wins.
    pub(super) fn print_builtin(&self, name: &str) -> Option<(bool, bool)> {
        let taken = || {
            self.sigs[self.module.id].contains_key(name) || self.module.imported_symbols.contains_key(name)
        };
        match name {
            "print" => Some((false, false)),
            "println" => Some((true, false)),
            "eprint" if !taken() => Some((false, true)),
            "eprintln" if !taken() => Some((true, true)),
            _ => None,
        }
    }

    pub(super) fn check_print(
        &mut self,
        newline: bool,
        stderr: bool,
        args: &[Expr],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        let args = args.iter().map(|a| self.check_printable(a)).collect::<Result<_, _>>()?;
        Ok(TExpr { kind: TExprKind::BuiltinPrint { newline, stderr, args }, ty: Type::Void, span })
    }

    pub(super) fn check_format_str(&mut self, parts: &[FmtPart], span: Span) -> Result<TExpr, CompileError> {
        let mut tparts = Vec::with_capacity(parts.len());
        let mut specs = Vec::with_capacity(parts.len());
        for p in parts {
            let (part, spec) = match p {
                FmtPart::Lit(s) => {
                    (TExpr { kind: TExprKind::StrLit(s.clone()), ty: Type::Str, span }, FmtSpec::default())
                }
                FmtPart::Expr(e, spec) => {
                    let value = self.check_printable(e)?;
                    self.check_spec(&value, spec)?;
                    (value, *spec)
                }
            };
            tparts.push(part);
            specs.push(spec);
        }
        if specs.iter().all(|s| *s == FmtSpec::default()) {
            specs.clear();
        }
        Ok(TExpr { kind: TExprKind::StrBuild { parts: tparts, specs, arena_slot: None }, ty: Type::Str, span })
    }

    fn check_printable(&mut self, e: &Expr) -> Result<TExpr, CompileError> {
        let value = self.check_expr(e)?;
        if value.ty == Type::Void {
            return Err(self.err("E0301", e.span, "cannot print a 'void' value"));
        }
        if value.ty.is_value_aggregate(self.struct_layouts) {
            return Err(self.err("E0301", e.span, "cannot print a value aggregate directly; print its fields"));
        }
        Ok(value)
    }

    fn check_spec(&self, value: &TExpr, spec: &FmtSpec) -> Result<(), CompileError> {
        let number = matches!(value.ty, Type::Int | Type::U8 | Type::Float | Type::Enum(_, _));
        let problem = if spec.precision.is_some() && value.ty != Type::Float {
            "a precision needs a 'float' value"
        } else if spec.zeros && !number {
            "zero padding needs a number"
        } else if *spec != FmtSpec::default() && matches!(value.ty, Type::Slice(_)) {
            "a slice has no width; format its elements"
        } else {
            return Ok(());
        };
        Err(self.err("E0301", value.span, format!("{problem}, found '{}'", value.ty)))
    }
}
