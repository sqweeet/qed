//! Constant slices and the variables of modules.
use crate::sema::ir::{Static, StaticValue};
use crate::syntax::ast::Type;

use super::alias;
use super::names::{c_string, func_name};
use super::units::Object;
use super::value::Val;
use super::CGen;

pub(super) fn objects(statics: &[Static]) -> Vec<Object> {
    statics.iter().map(object).collect()
}

fn object(data: &Static) -> Object {
    let name = func_name(&data.sym);
    let values: Vec<String> = data.values.iter().map(|v| value(v, data.elem.as_ref())).collect();
    // C has no arrays without elements.
    let count = values.len().max(1);
    let list = if values.is_empty() { "0".to_string() } else { values.join(", ") };
    let Some(elem) = &data.elem else {
        return Object {
            names: vec![name.clone()],
            definition: vec![format!("i64 {name}[] = {{ {list} }};\n")],
            declaration: format!("i64 {name}[{count}];\n"),
        };
    };
    let ty = alias::element(elem);
    Object {
        definition: vec![
            format!("const {ty} {name}_data[] = {{ {list} }};\n"),
            format!("const Sl {name} = {{ (void *){name}_data, {} }};\n", data.values.len()),
        ],
        declaration: format!("const {ty} {name}_data[{count}]; extern const Sl {name};\n"),
        names: vec![format!("{name}_data"), name],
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
