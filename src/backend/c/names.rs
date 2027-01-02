//! C spellings of QED names and string literals.
use std::collections::HashSet;
use std::fmt::Write;

/// Turns a symbol into a C identifier. Different symbols stay different: an
/// underscore that could be read as an escape is escaped itself.
pub(super) fn func_name(sym: &str) -> String {
    let mut s = String::from("q_");
    let bytes = sym.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        let escape = b == b'_' && bytes.get(i + 1) == Some(&b'x');
        if (b.is_ascii_alphanumeric() || b == b'_') && !escape {
            s.push(b as char);
        } else {
            write!(s, "_x{b:02x}").unwrap();
        }
    }
    s
}

pub(super) fn c_string(text: &str) -> String {
    let mut s = String::with_capacity(text.len() + 2);
    s.push('"');
    for &b in text.as_bytes() {
        match b {
            b'"' => s.push_str("\\\""),
            b'\\' => s.push_str("\\\\"),
            b'\n' => s.push_str("\\n"),
            // Two question marks could start a trigraph.
            b'?' => s.push_str("\\?"),
            0x20..=0x7e => s.push(b as char),
            // Always three digits, so a following digit is not absorbed.
            _ => write!(s, "\\{b:03o}").unwrap(),
        }
    }
    s.push('"');
    s
}

/// Names a debugger can show, or `v<slot>` when nobody looks.
pub(super) fn slot_names(names: &[String], debug: bool) -> Vec<String> {
    let mut seen = HashSet::new();
    names
        .iter()
        .enumerate()
        .map(|(slot, name)| {
            if !debug {
                return format!("v{slot}");
            }
            let clean = !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
            if clean && !is_reserved(name) && seen.insert(name.as_str()) {
                name.clone()
            } else {
                let name: String = name.chars().filter(char::is_ascii_alphanumeric).collect();
                format!("v{slot}_{name}")
            }
        })
        .collect()
}

/// Names that mean something else in the generated text.
fn is_reserved(name: &str) -> bool {
    const WORDS: &[&str] = &[
        "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum",
        "extern", "float", "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return",
        "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "typeof", "union", "unsigned",
        "void", "volatile", "while", "asm", "main", "linux", "unix", "i386", "i64", "u64", "u8", "printf",
        "exit", "calloc", "malloc", "free", "memcpy", "strlen", "strcmp", "many", "mdouble", "mptr", "mi8", "mi16",
        "mu16", "mi32", "mu32", "mf32", "eint", "edouble", "eptr", "erow", "ei8", "ei16", "eu16", "ei32", "eu32", "ef32",
    ];
    let numbered = |prefix: &str| {
        name.strip_prefix(prefix).is_some_and(|r| r.starts_with(|c: char| c.is_ascii_digit()))
    };
    WORDS.contains(&name)
        || super::call::is_libm(name)
        || name.starts_with(|c: char| c.is_ascii_uppercase() || c == '_' || c == 'q')
        || name.ends_with("_p")
        || name.ends_with("_n")
        || ["a", "ag", "cs", "next", "t", "v", "x", "s", "n"].into_iter().any(numbered)
}
