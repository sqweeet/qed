//! Names of the standard library that need no import.
//!
//! `Some(x)` reads as `Option.Some(x)`, and a module that uses `Option` without
//! an import gets one. A name that the module declares or imports is its own.
use std::collections::{BTreeMap, BTreeSet};

use crate::diagnostics::Span;
use crate::syntax::array;
use crate::syntax::ast::{tuple_name, ImportDecl, ModuleAst, Type};
use crate::syntax::number::Narrow;
use crate::syntax::token::{Token, TokenKind};

const NAMES: [(&str, &str); 10] = [
    ("Option", "std/option"),
    ("Result", "std/result"),
    ("Vec", "std/vec"),
    ("new_vec", "std/vec"),
    ("Map", "std/map"),
    ("new_map", "std/map"),
    ("Set", "std/set"),
    ("new_set", "std/set"),
    ("StrBuf", "std/strbuf"),
    ("new_strbuf", "std/strbuf"),
];

const TUPLES: [&str; 7] =
    ["__Tuple2", "__Tuple3", "__Tuple4", "__Tuple5", "__Tuple6", "__Tuple7", "__Tuple8"];

const VARIANTS: [(&str, &str); 4] = [("Some", "Option"), ("None", "Option"), ("Ok", "Result"), ("Err", "Result")];

#[derive(Debug, Clone, Default)]
pub(super) struct Prelude {
    /// Variants whose names mean something else in this module.
    taken: Vec<&'static str>,
    /// Where the module uses a name of the library for the first time.
    used: BTreeMap<&'static str, Span>,
    /// Structs and enums of the module that are called like a number type.
    own_numbers: Vec<String>,
    /// The lengths of its inline arrays.
    arrays: BTreeSet<usize>,
}

impl Prelude {
    /// Finds the variants that the module uses as names of its own.
    pub fn new(tokens: &[Token]) -> Self {
        let mut taken = Vec::new();
        let mut own_numbers = Vec::new();
        let mut in_import = false;
        for (i, token) in tokens.iter().enumerate() {
            match &token.kind {
                TokenKind::Import => in_import = true,
                TokenKind::Semicolon => in_import = false,
                TokenKind::Ident(name) => {
                    let before = |n: usize| i.checked_sub(n).map(|at| &tokens[at].kind);
                    let declared = match before(1) {
                        Some(TokenKind::Fn | TokenKind::Const | TokenKind::Struct | TokenKind::Enum) => true,
                        // `if let None = x` and `let Some(y) = x else` have a pattern there.
                        Some(TokenKind::Let) => {
                            let opens = tokens.get(i + 1).is_some_and(|next| next.kind == TokenKind::LParen);
                            !opens && !matches!(before(2), Some(TokenKind::If | TokenKind::While))
                        }
                        _ => false,
                    };
                    let is_type = matches!(before(1), Some(TokenKind::Struct | TokenKind::Enum));
                    let imported = in_import && matches!(before(1), Some(TokenKind::LBrace | TokenKind::Comma));
                    if (is_type || imported) && (name == "f32" || Narrow::parse(name).is_some()) {
                        own_numbers.push(name.clone());
                    }
                    if in_import || declared {
                        taken.extend(VARIANTS.iter().map(|(variant, _)| *variant).filter(|variant| variant == name));
                    }
                }
                _ => {}
            }
        }
        Self { taken, used: BTreeMap::new(), own_numbers, arrays: BTreeSet::new() }
    }

    /// The number type with this name, unless the module has a type of its
    /// own that is called so.
    pub fn number(&self, name: &str) -> Option<Type> {
        if self.own_numbers.iter().any(|own| own == name) {
            return None;
        }
        if name == "f32" { Some(Type::F32) } else { Narrow::parse(name).map(Type::Narrow) }
    }

    /// Writes the enum before a variant that stands alone.
    pub fn expand(&mut self, tokens: Vec<Token>) -> Vec<Token> {
        let mut out: Vec<Token> = Vec::with_capacity(tokens.len());
        // Variants are declared between the braces of an `enum`.
        let mut in_enum = false;
        let mut tokens = tokens.into_iter().peekable();
        while let Some(token) = tokens.next() {
            match &token.kind {
                TokenKind::Enum => in_enum = true,
                TokenKind::RBrace => in_enum = false,
                TokenKind::Ident(name) if !matches!(out.last(), Some(Token { kind: TokenKind::Dot, .. })) => {
                    let is_field = matches!(tokens.peek(), Some(Token { kind: TokenKind::Colon, .. }));
                    let variant = VARIANTS.iter().find(|(variant, _)| variant == name);
                    let owner = variant.filter(|(variant, _)| !in_enum && !is_field && !self.taken.contains(variant));
                    if let Some((_, owner)) = owner {
                        out.push(Token { kind: TokenKind::Ident(owner.to_string()), span: token.span });
                        out.push(Token { kind: TokenKind::Dot, span: token.span });
                    }
                    let used = owner.map_or(name.as_str(), |(_, owner)| owner);
                    if let Some((known, _)) = NAMES.iter().find(|(known, _)| *known == used) {
                        self.used.entry(known).or_insert(token.span);
                    }
                }
                _ => {}
            }
            out.push(token);
        }
        out
    }

    /// `(a, b)` needs a struct of `std/tuple`.
    pub fn need_tuple(&mut self, count: usize, span: Span) {
        let name = tuple_name(count);
        if let Some(known) = TUPLES.iter().find(|known| **known == name) {
            self.used.entry(known).or_insert(span);
        }
    }

    /// `T[16]` needs a struct of the module in `array.rs`.
    pub fn need_array(&mut self, len: usize) -> String {
        self.arrays.insert(len);
        array::array_name(len)
    }

    /// Takes over what the text between the braces of `f"{...}"` uses.
    pub fn merge(&mut self, inner: Self, span: Span) {
        for name in inner.used.into_keys() {
            self.used.entry(name).or_insert(span);
        }
    }

    /// Imports the names that the module uses and does not have.
    pub fn import(self, module: &mut ModuleAst) {
        if !self.arrays.is_empty() {
            module.imports.push(ImportDecl {
                target: array::MODULE.to_string(),
                is_string_path: false,
                alias: None,
                symbols: self.arrays.iter().map(|len| (array::array_name(*len), Span::dummy())).collect(),
                span: Span::dummy(),
            });
        }
        let missing: Vec<_> = self.used.into_iter().filter(|(name, _)| !has(module, name)).collect();
        for (name, span) in missing {
            let target = NAMES.iter().find(|(known, _)| *known == name).map(|(_, target)| target.to_string());
            module.imports.push(ImportDecl {
                target: target.unwrap_or_else(|| "std/tuple".to_string()),
                is_string_path: false,
                alias: None,
                symbols: vec![(name.to_string(), span)],
                span,
            });
        }
    }
}

fn has(module: &ModuleAst, name: &str) -> bool {
    module.imports.iter().any(|i| i.alias.as_deref() == Some(name) || i.symbols.iter().any(|(s, _)| s == name))
        || module.structs.iter().any(|s| s.name == name)
        || module.enums.iter().any(|e| e.name == name)
        || module.functions.iter().any(|f| f.name == name)
        || module.externs.iter().any(|f| f.name == name)
        || module.consts.iter().any(|c| c.name == name)
}
