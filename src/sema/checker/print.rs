//! print, println and format strings.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{Expr, ExprKind, FmtPart, FmtSpec, FmtStyle, Type};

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
        let mut shown = Vec::with_capacity(args.len());
        for arg in args {
            let value = self.check_value_to_print(arg)?;
            shown.push(self.show(value, arg.span)?);
        }
        Ok(TExpr { kind: TExprKind::BuiltinPrint { newline, stderr, args: shown }, ty: Type::Void, span })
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
                    let value = match spec.style {
                        FmtStyle::Joined => self.check_joined(e)?,
                        _ => self.check_value_to_print(e)?,
                    };
                    let is_text = value.ty == Type::Str;
                    let value = self.show(value, e.span)?;
                    let mut spec = *spec;
                    if spec.style == FmtStyle::Quoted && !is_text {
                        spec.style = FmtStyle::Plain;
                    }
                    self.check_spec(&value, &spec)?;
                    (value, spec)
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

    fn check_value_to_print(&mut self, e: &Expr) -> Result<TExpr, CompileError> {
        let value = self.check_expr(e)?;
        if value.ty == Type::Void {
            return Err(self.err("E0301", e.span, "cannot print a 'void' value"));
        }
        Ok(value)
    }

    /// The slice in `{names:,}`.
    fn check_joined(&mut self, e: &Expr) -> Result<TExpr, CompileError> {
        let value = self.check_expr(e)?;
        if self.vec_layout(&value.ty).is_none() {
            return Ok(value);
        }
        let all = ExprKind::Range { base: Box::new(e.clone()), start: None, end: None };
        self.check_expr(&Expr { kind: all, span: e.span })
    }

    fn check_spec(&self, value: &TExpr, spec: &FmtSpec) -> Result<(), CompileError> {
        let whole = matches!(value.ty, Type::Int | Type::U8);
        let number = whole || value.ty == Type::Float;
        let slice = matches!(value.ty, Type::Slice(_));
        let problem = if matches!(spec.style, FmtStyle::Hex | FmtStyle::UpperHex | FmtStyle::Binary) && !whole {
            "the layouts 'x', 'X' and 'b' need an 'int' or 'u8' value"
        } else if spec.style == FmtStyle::Joined && !(slice && self.prints_itself(&value.ty)) {
            "the layout ',' needs a slice or a Vec of numbers or text"
        } else if spec.precision.is_some() && value.ty != Type::Float {
            "a precision needs a 'float' value"
        } else if spec.zeros && !number {
            "zero padding needs a number"
        } else if slice && (FmtSpec { style: FmtStyle::Plain, ..*spec }) != FmtSpec::default() {
            "a slice has no width; format its elements"
        } else {
            return Ok(());
        };
        Err(self.err("E0301", value.span, format!("{problem}, found '{}'", value.ty)))
    }
}
