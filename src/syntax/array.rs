//! Inline arrays of an `extern struct`: `data: u8[16];`.
//!
//! `T[16]` is the generic struct `__qed_array_16<T>` with 16 fields, so that
//! copies, `==` and the layout need no rules of their own. The structs and the
//! functions that reach an element by its index are written here, in a module
//! that has no file.
use std::collections::BTreeSet;
use std::fmt::Write;

use crate::syntax::ast::{ImportDecl, ModuleAst};
use crate::syntax::lexer::Lexer;
use crate::syntax::parser::Parser;

/// Starts the names of the structs.
pub const ARRAY: &str = "__qed_array_";
/// What modules with such fields import. No file can have this name.
pub const MODULE: &str = "inline arrays\0";
/// The paths of real modules begin at the root.
pub const PATH: &str = "array.qed";
/// C code rarely has longer ones in a struct, and every element is a field.
pub const MAX_LEN: usize = 4096;

pub fn array_name(len: usize) -> String {
    format!("{ARRAY}{len}")
}

/// The length in the name of the struct or of an instance: `__qed_array_16__u8`.
pub fn array_len(name: &str) -> Option<usize> {
    let rest = name.strip_prefix(ARRAY)?;
    rest.split_once("__").map_or(rest, |(len, _)| len).parse().ok()
}

/// The lengths that the modules use.
pub(super) fn lengths<'a>(imports: impl Iterator<Item = &'a ImportDecl>) -> BTreeSet<usize> {
    let names = imports.filter(|import| import.target == MODULE).flat_map(|import| &import.symbols);
    names.filter_map(|(name, _)| array_len(name)).collect()
}

/// `set` and `get` are what `a[i] = x` and `a[i]` call. A struct inside of the
/// array is changed where it is, through `raw` and `bound`.
pub(super) fn module(lengths: &BTreeSet<usize>) -> (String, ModuleAst) {
    let mut text = String::new();
    for &len in lengths {
        let name = array_name(len);
        write!(text, "extern struct {name}<T> {{").unwrap();
        (0..len).for_each(|i| write!(text, " _{i}: T;").unwrap());
        write!(
            text,
            " }}
impl<T> {name}<T> {{
    fn get(self, i: int) -> T requires i >= 0 && i < {len} {{ return (self as *T)[i]; }}
    fn set(self, i: int, value: T) requires i >= 0 && i < {len} {{ (self as *T)[i] = value; }}
    fn bound(i: int) -> int requires i >= 0 && i < {len} ensures result == i {{ return i; }}
    fn count(self) -> int ensures result == {len} {{ return {len}; }}
    fn raw(self) -> *T {{ return self as *T; }}
}}
"
        )
        .unwrap();
    }
    let tokens = Lexer::new(PATH, &text).tokenize().expect("the text above");
    let ast = Parser::new(PATH, &text, tokens).parse_module().expect("the text above");
    (text, ast)
}
