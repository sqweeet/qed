//! Constant slices and the variables of modules.
use std::fmt::Write;

use crate::sema::ir::{Static, StaticValue};
use crate::syntax::ast::Type;

use super::alias;
use super::names::{c_string, func_name};
use super::value::Val;
use super::CGen;

pub(super) fn emit(statics: &[Static], out: &mut String) {
    for data in statics {
        let name = func_name(&data.sym);
        let values: Vec<String> = data.values.iter().map(|v| value(v, data.elem.as_ref())).collect();
        // C has no arrays without elements.
        let values = if values.is_empty() { "0".to_string() } else { values.join(", ") };
        let ty = match &data.elem {
            None => {
                writeln!(out, "static i64 {name}[] = {{ {values} }};").unwrap();
                continue;
            }
            Some(elem) => alias::element(elem),
        };
        writeln!(out, "static const {ty} {name}_data[] = {{ {values} }};").unwrap();
        writeln!(out, "static const Sl {name} = {{ (void *){name}_data, {} }};", data.values.len()).unwrap();
    }
}

fn value(value: &StaticValue, elem: Option<&Type>) -> String {
    match value {
        StaticValue::Word(bits) if elem == Some(&Type::Float) => {
            let x = f64::from_bits(*bits as u64);
            let sign = if x.is_sign_negative() { "-" } else { "" };
            match x {
                _ if x.is_nan() => format!("{sign}__builtin_nan(\"{:#x}\")", *bits & 0x7_ffff_ffff_ffff),
                _ if x.is_infinite() => format!("{sign}__builtin_inf()"),
                // The shortest text that reads back as the same number.
                _ => format!("{x:e}"),
            }
        }
        StaticValue::Word(bits) if elem == Some(&Type::F32) => {
            let x = f32::from_bits(*bits as u32);
            let sign = if x.is_sign_negative() { "-" } else { "" };
            match x {
                _ if x.is_nan() => format!("{sign}__builtin_nanf(\"{:#x}\")", *bits & 0x3f_ffff),
                _ if x.is_infinite() => format!("{sign}__builtin_inff()"),
                _ => format!("{x:e}f"),
            }
        }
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
