//! Constant slices and the variables of modules.
use std::fmt::Write;

use crate::sema::ir::{Static, StaticValue};
use crate::syntax::ast::Type;

use super::names::{c_string, func_name};
use super::value::Val;
use super::CGen;

pub(super) fn emit(statics: &[Static], out: &mut String) {
    for data in statics {
        let name = func_name(&data.sym);
        let values: Vec<String> = data.values.iter().map(value).collect();
        // C has no arrays without elements.
        let values = if values.is_empty() { "0".to_string() } else { values.join(", ") };
        let ty = match &data.elem {
            None => {
                writeln!(out, "static i64 {name}[] = {{ {values} }};").unwrap();
                continue;
            }
            Some(Type::U8) => "u8",
            Some(Type::Narrow(n)) => match n.bytes() {
                1 => "signed char",
                2 => "unsigned short",
                _ => "unsigned",
            },
            // The bits of the number.
            Some(Type::F32) => "unsigned",
            Some(Type::Str | Type::Slice(_)) => "void *const",
            Some(_) => "i64",
        };
        writeln!(out, "static const {ty} {name}_data[] = {{ {values} }};").unwrap();
        writeln!(out, "static const Sl {name} = {{ (void *){name}_data, {} }};", data.values.len()).unwrap();
    }
}

fn value(value: &StaticValue) -> String {
    match value {
        // The smallest number has no literal of its own.
        StaticValue::Word(i64::MIN) => "(-9223372036854775807LL - 1)".to_string(),
        StaticValue::Word(n) => format!("{n}LL"),
        StaticValue::Text(text) => format!("(void *){}", c_string(text)),
        StaticValue::Slice(sym) => format!("(void *)&{}", func_name(sym)),
    }
}

impl CGen<'_> {
    /// The address of static data, with the parts of a slice.
    pub(super) fn static_ref(&self, sym: &str) -> Option<Val> {
        let data = self.statics.iter().find(|data| data.sym == sym)?;
        let name = func_name(sym);
        Some(match data.elem {
            Some(_) => Val {
                parts: Some((format!("((void *){name}_data)"), data.values.len().to_string())),
                ..Val::atom(format!("((Sl *)&{name})"))
            },
            None => Val::atom(format!("((void *){name})")),
        })
    }
}
