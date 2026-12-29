//! Constant slices and the variables of modules in assembly.
use std::fmt::Write;

use crate::sema::ir::{Static, StaticValue};
use crate::syntax::ast::Type;

/// How an assembler names things.
pub(super) struct Style {
    /// Sections for data that never changes, but holds addresses, and for data
    /// that does.
    pub constant: &'static str,
    pub variable: &'static str,
    pub symbol: fn(&str) -> String,
}

/// `text` gives the label of a string.
pub(super) fn emit(statics: &[Static], style: &Style, mut text: impl FnMut(&str) -> String) -> String {
    let mut out = String::new();
    for data in statics {
        let sym = (style.symbol)(&data.sym);
        let section = if data.elem.is_some() { style.constant } else { style.variable };
        writeln!(out, ".section {section}\n    .p2align 3\n{sym}:").unwrap();
        if data.elem.is_some() {
            writeln!(out, "    .quad {sym}_data, {}\n{sym}_data:", data.values.len()).unwrap();
        }
        let size = match data.elem.as_ref().and_then(Type::packed_bytes) {
            Some(1) => ".byte",
            Some(2) => ".short",
            Some(4) => ".long",
            _ => ".quad",
        };
        for row in data.values.chunks(16) {
            let values: Vec<String> = row
                .iter()
                .map(|value| match value {
                    StaticValue::Word(n) => n.to_string(),
                    StaticValue::Text(s) => text(s),
                    StaticValue::Slice(sym) => (style.symbol)(sym),
                })
                .collect();
            writeln!(out, "    {size} {}", values.join(", ")).unwrap();
        }
    }
    out
}
