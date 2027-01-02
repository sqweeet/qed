//! Error messages name types the way the program does: `Vec<str>`, not
//! `m1.Vec__str`. Types of one name from two modules in one message get their
//! modules: `one.Pair` and `two.Pair`.
use std::collections::{BTreeSet, HashMap, HashSet};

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
    /// The same with the modules of the arguments: `Box__m1_Pair` -> `Box<m1.Pair>`
    marked: HashMap<String, String>,
    /// `m1.Vec__str`
    types: HashSet<String>,
    /// `m1` -> `one`, or as much of its path as it takes to know it.
    modules: HashMap<String, String>,
}

/// How much of a type an error message names.
#[derive(Clone, Copy, PartialEq)]
enum Detail {
    Short,
    /// The modules of the arguments of a generic type.
    Marked,
}

impl Names {
    /// Remembers the name of a generic instance.
    pub(super) fn add(&mut self, symbol: &str, template: &str, args: &[Type]) {
        let text = |detail| {
            let args = args.iter().map(|ty| self.text(ty, detail)).collect::<Vec<_>>().join(", ");
            match array_len(template) {
                Some(len) => format!("{args}[{len}]"),
                None if template.starts_with(TUPLE) => format!("({args})"),
                None => format!("{template}<{args}>"),
            }
        };
        let (shown, marked) = (text(Detail::Short), text(Detail::Marked));
        self.instances.insert(symbol.to_string(), shown);
        self.marked.insert(symbol.to_string(), marked);
    }

    pub(super) fn add_closure(&mut self, symbol: &str, params: &[Type], ret: &Type) {
        let ty = Type::Closure { params: params.to_vec(), ret: Box::new(ret.clone()) };
        let (shown, marked) = (self.text(&ty, Detail::Short), self.text(&ty, Detail::Marked));
        self.instances.insert(symbol.to_string(), shown);
        self.marked.insert(symbol.to_string(), marked);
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
        let paths: Vec<Vec<String>> = program.modules.iter().map(|module| {
            let path = module.path.with_extension("");
            path.components().rev().map(|part| part.as_os_str().to_string_lossy().into_owned()).collect()
        }).collect();
        let main = program.modules.first().and_then(|module| module.path.parent());
        for (module, path) in program.modules.iter().zip(&paths) {
            let is_known = |len: &usize| paths.iter().filter(|other| other.starts_with(&path[..*len])).count() == 1;
            // Next to the main file it is the path of an import.
            let len = match main.and_then(|main| module.path.strip_prefix(main).ok()) {
                Some(path) => path.components().count(),
                None => (1..=path.len()).find(is_known).unwrap_or(1).min(path.len()),
            };
            let label: Vec<&str> = path[..len].iter().rev().map(String::as_str).collect();
            names.modules.insert(format!("m{}", module.id), label.join("."));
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
        self.text(ty, Detail::Short)
    }

    fn text(&self, ty: &Type, detail: Detail) -> String {
        let of = |module: Option<&str>, symbol: &str, name: &str| match (detail, module) {
            (Detail::Marked, _) if self.marked.contains_key(symbol) => self.marked[symbol].clone(),
            (Detail::Marked, Some(module)) => format!("{}.{name}", module.trim_start_matches("__")),
            _ => self.instances.get(symbol).map_or(name, String::as_str).to_string(),
        };
        match ty {
            Type::Pointer(inner) => format!("*{}", self.text(inner, detail)),
            Type::Slice(inner) => format!("{}[]", self.text(inner, detail)),
            Type::Struct(module, name) => of(module.as_deref(), name, name),
            Type::Enum(key, name) => {
                let (module, symbol) = key.split_once("::").map_or((None, key.as_str()), |(m, s)| (Some(m), s));
                of(module, symbol, name)
            }
            Type::Fn { params, ret } | Type::Closure { params, ret } => {
                let word = if matches!(ty, Type::Fn { .. }) { "fn" } else { "closure" };
                let params = params.iter().map(|p| self.text(p, detail)).collect::<Vec<_>>();
                format!("{word}({}) -> {}", params.join(", "), self.text(ret, detail))
            }
            other => other.to_string(),
        }
    }

    pub fn fix(&self, mut error: CompileError) -> CompileError {
        // The types that share a short name, by that name.
        let mut same: HashMap<String, BTreeSet<String>> = HashMap::new();
        for text in [Some(&error.message), error.hint.as_ref()].into_iter().flatten() {
            self.collect(text, &mut same);
        }
        let mut name = |ty: &str, short: &str| match &same[short] {
            // `Box<one.Pair>` next to `two.Pair`.
            types if types.len() < 2 => {
                let mut inner = HashMap::new();
                self.collect(self.marked(ty).unwrap_or_default(), &mut inner);
                let is_clear = inner.keys().all(|short| same[short].len() < 2);
                if is_clear { short.to_string() } else { self.with_modules(ty) }
            }
            types => {
                let marked: HashSet<String> = types.iter().map(|ty| self.with_modules(ty)).collect();
                let module = ty.split('.').next().and_then(|module| self.modules.get(module));
                match module {
                    Some(module) if marked.len() < types.len() => format!("{module}.{}", self.with_modules(ty)),
                    _ => self.with_modules(ty),
                }
            }
        };
        error.message = self.fix_text(&error.message, &mut name);
        error.hint = error.hint.map(|hint| self.fix_text(&hint, &mut name));
        error.more = error.more.into_iter().map(|e| self.fix(e)).collect();
        error
    }

    /// The types in a text and those that they are made of, by short names.
    fn collect(&self, text: &str, same: &mut HashMap<String, BTreeSet<String>>) {
        self.fix_text(text, &mut |ty, short| {
            same.entry(short.to_string()).or_default().insert(ty.to_string());
            if let Some(marked) = self.marked(ty) {
                self.collect(marked, same);
            }
            String::new()
        });
    }

    fn marked(&self, ty: &str) -> Option<&str> {
        self.marked.get(ty.split_once('.')?.1).map(String::as_str)
    }

    /// `m1.Pair` is `one.Pair`, and `m0.Box__m1_Pair` is `Box<one.Pair>`.
    fn with_modules(&self, ty: &str) -> String {
        let mut rest = self.marked(ty).unwrap_or(ty);
        let is_word = |c: char| c.is_alphanumeric() || c == '_';
        let mut out = String::new();
        while let Some(start) = rest.find(is_word) {
            let end = rest[start..].find(|c| !is_word(c)).map_or(rest.len(), |len| start + len);
            let word = &rest[start..end];
            let module = if rest[end..].starts_with('.') { self.modules.get(word) } else { None };
            out.push_str(&rest[..start]);
            out.push_str(module.map_or(word, String::as_str));
            rest = &rest[end..];
        }
        out + rest
    }

    /// `name` turns a type such as `m1.Vec__str` and its short name into text.
    fn fix_text(&self, text: &str, name: &mut dyn FnMut(&str, &str) -> String) -> String {
        let is_word = |c: char| c.is_alphanumeric() || c == '_';
        let mut out = String::with_capacity(text.len());
        let mut rest = text;
        while let Some(start) = rest.find(is_word) {
            out.push_str(&rest[..start]);
            rest = &rest[start..];
            let word_end = |s: &str| s.find(|c| !is_word(c)).unwrap_or(s.len());
            let end = word_end(rest);
            let after = rest[end..].strip_prefix('.').map_or(0, word_end);
            // `m1.` is dropped in front of a type of that module only.
            let whole = end + 1 + after;
            let ty = if after > 0 { rest[..whole].trim_start_matches("__") } else { "" };
            if self.types.contains(ty) {
                let symbol = &rest[end + 1..whole];
                out.push_str(&name(ty, self.instances.get(symbol).map_or(symbol, String::as_str)));
                rest = &rest[whole..];
                continue;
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
