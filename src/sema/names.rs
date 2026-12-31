//! Error messages name types the way the program does: `Vec<str>`, not
//! `m1.Vec__str`.
use std::collections::{HashMap, HashSet};

use crate::diagnostics::CompileError;
use crate::syntax::array::array_len;
use crate::syntax::ast::{Type, FN_VALUE, TUPLE};
use crate::syntax::loader::Program;

use super::checker::clone::CLONE;
use super::checker::equal::SAME;
use super::checker::key::HASH;
use super::checker::show::SHOW;
use super::closures::CALL;

/// The functions that print, compare, copy or hash values, see `checker/show.rs`.
const WRITTEN: [(&str, &str); 4] =
    [(SHOW, "<print>"), (SAME, "<compare>"), (CLONE, "<clone>"), (HASH, "<hash>")];

/// Did the compiler write the function with this shown name?
pub(crate) fn is_written(name: &str) -> bool {
    WRITTEN.iter().any(|(_, shown)| name.ends_with(shown))
}

#[derive(Debug, Clone, Default)]
pub struct Names {
    /// `Vec__str` -> `Vec<str>`
    instances: HashMap<String, String>,
    /// `m1.Vec__str`
    types: HashSet<String>,
}

impl Names {
    /// Remembers the name of a generic instance.
    pub(super) fn add(&mut self, symbol: &str, template: &str, args: &[Type]) {
        let args = args.iter().map(|ty| self.shown(ty)).collect::<Vec<_>>();
        let args = args.join(", ");
        let shown = match array_len(template) {
            Some(len) => format!("{args}[{len}]"),
            None if template.starts_with(TUPLE) => format!("({args})"),
            None => format!("{template}<{args}>"),
        };
        self.instances.insert(symbol.to_string(), shown);
    }

    pub(super) fn add_closure(&mut self, symbol: &str, params: &[Type], ret: &Type) {
        let params = params.iter().map(|ty| self.shown(ty)).collect::<Vec<_>>();
        let name = format!("closure({}) -> {}", params.join(", "), self.shown(ret));
        self.instances.insert(symbol.to_string(), name);
    }

    pub(super) fn add_shown(&mut self, symbol: &str, shown: String) {
        self.instances.insert(symbol.to_string(), shown);
    }

    pub(super) fn with_types(&self, program: &Program) -> Self {
        let mut names = self.clone();
        for module in &program.modules {
            let own = module.ast.structs.iter().map(|s| &s.name).chain(module.ast.enums.iter().map(|e| &e.name));
            names.types.extend(own.map(|name| format!("m{}.{name}", module.id)));
        }
        names
    }

    /// `__impl_Vec__int__get` is `Vec<int>.get`.
    pub(super) fn function(&self, symbol: &str) -> String {
        let shown = |name: &str| self.instances.get(name).map_or(name, String::as_str).to_string();
        if let Some((line, _)) = symbol.strip_prefix(FN_VALUE).and_then(|rest| rest.split_once('_')) {
            return format!("fn at line {line}");
        }
        if let Some((_, shown)) = WRITTEN.iter().find(|(prefix, _)| symbol.starts_with(prefix)) {
            return shown.to_string();
        }
        if let Some(closure) = symbol.strip_prefix(CALL) {
            return format!("<{}>", shown(closure));
        }
        match symbol.strip_prefix("__impl_").and_then(|rest| rest.rsplit_once("__")) {
            Some((object, method)) => format!("{}.{method}", shown(object)),
            None => shown(symbol),
        }
    }

    pub(super) fn shown(&self, ty: &Type) -> String {
        match ty {
            Type::Pointer(inner) => format!("*{}", self.shown(inner)),
            Type::Slice(inner) => format!("{}[]", self.shown(inner)),
            Type::Struct(_, name) => self.instances.get(name).unwrap_or(name).clone(),
            Type::Enum(key, name) => {
                let symbol = key.rsplit("::").next().unwrap_or(key);
                self.instances.get(symbol).unwrap_or(name).clone()
            }
            Type::Fn { params, ret } | Type::Closure { params, ret } => {
                let word = if matches!(ty, Type::Fn { .. }) { "fn" } else { "closure" };
                let params = params.iter().map(|p| self.shown(p)).collect::<Vec<_>>();
                format!("{word}({}) -> {}", params.join(", "), self.shown(ret))
            }
            other => other.to_string(),
        }
    }

    pub fn fix(&self, mut error: CompileError) -> CompileError {
        error.message = self.fix_text(&error.message);
        error.hint = error.hint.map(|hint| self.fix_text(&hint));
        error.more = error.more.into_iter().map(|e| self.fix(e)).collect();
        error
    }

    fn fix_text(&self, text: &str) -> String {
        let is_word = |c: char| c.is_alphanumeric() || c == '_';
        let mut out = String::with_capacity(text.len());
        let mut rest = text;
        while let Some(start) = rest.find(is_word) {
            out.push_str(&rest[..start]);
            rest = &rest[start..];
            let word_end = |s: &str| s.find(|c| !is_word(c)).unwrap_or(s.len());
            let mut end = word_end(rest);
            let after = rest[end..].strip_prefix('.').map_or(0, word_end);
            // `m1.` is dropped in front of a type of that module only.
            let whole = end + 1 + after;
            if after > 0 && self.types.contains(rest[..whole].trim_start_matches("__")) {
                rest = &rest[end + 1..];
                end = after;
            }
            let word = &rest[..end];
            if word.starts_with(FN_VALUE) {
                out.push_str(&self.function(word));
            } else {
                out.push_str(self.instances.get(word).map_or(word, String::as_str));
            }
            rest = &rest[end..];
        }
        out + rest
    }
}
