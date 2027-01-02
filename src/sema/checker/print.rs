//! print, println and format strings.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{Stream, TExpr, TExprKind};
use crate::syntax::ast::{Expr, ExprKind, FmtPart, FmtSpec, FmtStyle, Type};

use super::narrow::convert;
use super::FnChecker;

impl FnChecker<'_> {
    /// `(newline, stream)` if `name` is a builtin here. The stderr pair came
    /// later, so a function of the program with the same name wins.
    pub(super) fn print_builtin(&self, name: &str) -> Option<(bool, Stream)> {
        let taken = || {
            self.sigs[self.module.id].contains_key(name) || self.module.imported_symbols.contains_key(name)
        };
        match name {
            "print" => Some((false, Stream::Out)),
            "println" => Some((true, Stream::Out)),
            "eprint" if !taken() => Some((false, Stream::Err)),
            "eprintln" if !taken() => Some((true, Stream::Err)),
            _ => None,
        }
    }

    pub(super) fn check_print(
        &mut self,
        newline: bool,
        to: Stream,
        args: &[Expr],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        let mut shown = Vec::with_capacity(args.len());
        for arg in args {
            let value = self.check_value_to_print(arg)?;
            shown.push(self.show(value, arg.span)?);
        }
        Ok(TExpr { kind: TExprKind::BuiltinPrint { newline, to, args: shown }, ty: Type::Void, span })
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
                    // The digits of a negative number are those of its own width.
                    let digits = matches!(spec.style, FmtStyle::Hex | FmtStyle::UpperHex | FmtStyle::Binary);
                    let value = match value.ty {
                        Type::Narrow(n) if digits && n.is_signed() => convert(value, &n.unsigned()),
                        _ => value,
                    };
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
        let whole = value.ty.is_integer();
        let number = whole || value.ty.is_float();
        let slice = matches!(value.ty, Type::Slice(_));
        let problem = if matches!(spec.style, FmtStyle::Hex | FmtStyle::UpperHex | FmtStyle::Binary) && !whole {
            "the layouts 'x', 'X' and 'b' need a whole number"
        } else if spec.style == FmtStyle::Joined && !(slice && self.prints_itself(&value.ty)) {
            "the layout ',' needs a slice or a Vec of numbers or text"
        } else if spec.precision.is_some() && !value.ty.is_float() {
            "a precision needs a 'float' or 'f32' value"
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
