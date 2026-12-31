//! `extern struct` as a C type of its own. The C compiler then passes and
//! returns the value as the ABI of the target asks, and confirms the layout
//! QED computed.
use std::collections::HashMap;
use std::fmt::Write;

use crate::sema::ir::StructLayout;
use crate::syntax::array::array_len;
use crate::syntax::ast::Type;

use super::units::Item;
use super::CGen;

#[derive(Default)]
pub(super) struct CStructs {
    names: HashMap<String, String>,
    /// The declarations. A struct follows the structs inside of it.
    pub items: Vec<Item>,
}

impl CGen<'_> {
    pub(super) fn c_struct(&mut self, ty: &Type) -> Option<String> {
        let layouts: &HashMap<String, StructLayout> = self.layouts;
        let Type::Struct(Some(module), name) = ty else { return None };
        let layout = ty.struct_layout(layouts).filter(|l| l.c_align.is_some())?;
        let key = format!("{module}::{name}");
        if let Some(name) = self.c_structs.names.get(&key) {
            return Some(name.clone());
        }
        let mut fields = String::new();
        let mut checks = String::new();
        let len = array_len(name);
        if let Some(len) = len {
            let elem = self.ctype(&layout.fields[0].1);
            write!(fields, " {elem} f0[{len}];").unwrap();
        }
        for (i, (_, ty, offset)) in layout.fields.iter().enumerate().filter(|_| len.is_none()) {
            let c = match ty {
                Type::Bool => "u8".to_string(),
                _ => self.ctype(ty),
            };
            write!(fields, " {c} f{i};").unwrap();
            write!(checks, " && __builtin_offsetof(CS, f{i}) == {offset}").unwrap();
        }
        let name = format!("cs{}", self.c_structs.names.len());
        let text = format!(
            "typedef struct QANY {{{fields} }} {name};\n_Static_assert(sizeof({name}) == {}{}, \"C layout\");\n",
            layout.size_bytes,
            checks.replace("CS", &name),
        );
        self.c_structs.items.push(Item::new(&[&name], text));
        self.c_structs.names.insert(key, name.clone());
        Some(name)
    }
}
