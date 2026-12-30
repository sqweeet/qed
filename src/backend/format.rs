//! Turns print arguments and format strings into a template for the C runtime
//! (`runtime/format.c` describes the syntax) and the values it needs.
use std::collections::HashMap;
use std::fmt::Write;

use crate::sema::ir::{StructLayout, TExpr, TExprKind};
use crate::syntax::ast::{FmtSpec, FmtStyle, Narrow, Type};

pub(super) const PRINT: &str = "qed_rt_print";
pub(super) const FORMAT: &str = "qed_rt_format";

pub(super) struct Template<'a> {
    pub text: String,
    /// In order of evaluation, one 8-byte value each.
    pub values: Vec<&'a TExpr>,
}

impl<'a> Template<'a> {
    pub fn print(args: &'a [TExpr], newline: bool, layouts: &HashMap<String, StructLayout>) -> Self {
        let mut t = Template { text: String::new(), values: Vec::new() };
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                t.text.push(' ');
            }
            t.part(arg, FmtSpec::default(), layouts);
        }
        if newline {
            t.text.push('\n');
        }
        t
    }

    pub fn string(parts: &'a [TExpr], specs: &[FmtSpec], layouts: &HashMap<String, StructLayout>) -> Self {
        let mut t = Template { text: String::new(), values: Vec::new() };
        for (i, part) in parts.iter().enumerate() {
            t.part(part, specs.get(i).copied().unwrap_or_default(), layouts);
        }
        t
    }

    /// The whole text when no value has to be converted at run time.
    pub fn literal(&self) -> Option<String> {
        self.values.is_empty().then(|| self.text.replace("%%", "%"))
    }

    fn part(&mut self, e: &'a TExpr, spec: FmtSpec, layouts: &HashMap<String, StructLayout>) {
        if let (TExprKind::StrLit(s), true) = (&e.kind, spec == FmtSpec::default()) {
            // A string ends at its first zero byte, also when it is a literal.
            let s = s.split('\0').next().unwrap_or_default();
            self.text.push_str(&s.replace('%', "%%"));
            return;
        }
        self.text.push('%');
        if let Some(right) = spec.right {
            self.text.push(if right { '>' } else { '<' });
        }
        if spec.zeros {
            self.text.push('0');
        }
        if spec.width > 0 {
            write!(self.text, "{}", spec.width).unwrap();
        }
        if let Some(p) = spec.precision {
            write!(self.text, ".{p}").unwrap();
        }
        match &e.ty {
            Type::Slice(elem) if !elem.is_value_aggregate(layouts) => {
                self.text.push(if spec.style == FmtStyle::Joined { ',' } else { '[' });
                self.text.push(element(elem));
            }
            Type::Str if spec.style == FmtStyle::Quoted => self.text.push('q'),
            ty => self.text.push(match spec.style {
                FmtStyle::Hex => 'x',
                FmtStyle::UpperHex => 'X',
                FmtStyle::Binary => 'B',
                _ => kind(ty),
            }),
        }
        self.values.push(e);
    }
}

fn kind(ty: &Type) -> char {
    match ty {
        Type::Narrow(Narrow::U64) => 'U',
        Type::Int | Type::U8 | Type::Narrow(_) | Type::Enum(_, _) => 'i',
        Type::Float => 'f',
        Type::F32 => 'F',
        Type::Str => 's',
        Type::Bool => 'b',
        _ => 'p',
    }
}

/// Numbers that are packed in a slice have kinds of their own there.
fn element(ty: &Type) -> char {
    match ty {
        Type::U8 | Type::Narrow(Narrow::U8) => 'u',
        Type::Narrow(Narrow::I8) => 'a',
        Type::Narrow(Narrow::I16) => 'h',
        Type::Narrow(Narrow::U16) => 'H',
        Type::Narrow(Narrow::I32) => 'w',
        Type::Narrow(Narrow::U32) => 'W',
        other => kind(other),
    }
}
