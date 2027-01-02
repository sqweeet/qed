//! Keys of `Map` and `Set`: `__qed_hash(key)`, `__qed_eq(a, b)`, and
//! `__qed_is_text(key)` with `__qed_text(key)` for what only text keys need.
//!
//! For a struct and an enum with payloads the compiler writes the hash as a
//! function in QED, like the comparison in `equal.rs`:
//! `return __qed_hash((value.x as int) * 31 + (value.y as int));`.
use std::fmt::Write;

use crate::diagnostics::{CompileError, Span};
use crate::sema::closures::closure_name;
use crate::sema::infer::{module_id, to_source, Written};
use crate::sema::ir::*;
use crate::sema::mono::mangle_type;
use crate::syntax::ast::*;
use crate::syntax::loader::{LoadedModule, Program};

use super::show::home;
use super::typecall::call;
use super::{FnChecker, Tables};

/// Starts the name of such a function.
pub(crate) const HASH: &str = "__qed_hash_";
/// Large and odd, so that small fields do not cancel each other out.
const SPREAD: i64 = 0x1E37_79B9_7F4A_7C15;

/// Reports every `Map` with impossible keys where the program asks for it.
pub(crate) fn check_keys<'p>(program: &'p Program, tables: &Tables) -> Vec<CompileError> {
    let mut errors = Vec::new();
    let objects = |module: &'p LoadedModule| module.ast.structs.iter().map(move |object| (module.id, object));
    let all: Vec<(usize, &StructDecl)> = program.modules.iter().flat_map(objects).collect();
    let layout = |(module, object): &(usize, &StructDecl)| &tables.struct_layouts[&format!("m{module}::{}", object.name)];
    for map in &all {
        let Some((.., key, _)) = &layout(map).map_drop else { continue };
        let Some(problem) = FnChecker::new(&program.modules[map.0], tables, "", Type::Void).key_problem(key) else {
            continue;
        };
        // The map of a `Set<T>` is there because of the set.
        let own = Type::Pointer(Box::new(Type::Struct(Some(format!("m{}", map.0)), map.1.name.clone())));
        let around = all.iter().find(|object| {
            object.1.used_at.is_some() && layout(object).fields.iter().any(|(_, ty, _)| *ty == own)
        });
        let (module, span) = around.unwrap_or(map).1.used_at.unwrap_or((map.0, map.1.span));
        let module = &program.modules[module];
        let message = format!("a '{key}' cannot be a key of a Map or Set: {problem}");
        errors.push(
            CompileError::with_span("E0301", &module.display_name, &module.source, span, message)
                .with_hint("keys are int, u8, i32 and the other whole numbers, bool, str, enums, and structs of these"),
        );
    }
    errors
}

impl FnChecker<'_> {
    pub(super) fn check_hash(&mut self, args: &[Expr], span: Span) -> Result<TExpr, CompileError> {
        let [arg] = args else { return Err(self.err("E0318", span, "__qed_hash expects 1 argument")) };
        let key = self.check_expr(arg)?;
        debug_assert!(self.key_problem(&key.ty).is_none(), "see `check_keys`");
        let int = |kind| TExpr { kind, ty: Type::Int, span };
        match key.ty.clone() {
            Type::Str => self.key_helper("hash_str_key", vec![key], Type::Int, span),
            Type::Int => self.key_helper("hash_int_key", vec![key], Type::Int, span),
            ty if self.compares_content(&ty) => {
                let module = home(&ty).unwrap_or(0);
                let source = to_source(&ty);
                let name = format!("{HASH}{}", mangle_type(&source));
                if let Some(sig) = self.sigs[module].get(&name) {
                    return Ok(call(sig, vec![key], span));
                }
                let text = format!("fn {name}(value: int) -> int {{ {} }}", self.hash_body(&ty));
                let written = Written { ty: source, typed: 1, returns: false, text };
                self.generics.written.borrow_mut().insert((module, name), written);
                Ok(int(TExprKind::IntLit(0)))
            }
            from_ty => {
                let number = int(TExprKind::Cast { expr: Box::new(key), from_ty, to_ty: Type::Int });
                self.key_helper("hash_int_key", vec![number], Type::Int, span)
            }
        }
    }

    /// Is the key a `str`? Only its type counts, nothing is evaluated.
    pub(super) fn check_is_text(&mut self, args: &[Expr], span: Span) -> Result<TExpr, CompileError> {
        let [arg] = args else { return Err(self.err("E0318", span, "__qed_is_text expects 1 argument")) };
        let is_text = self.check_expr(arg)?.ty == Type::Str;
        Ok(TExpr { kind: TExprKind::BoolLit(is_text), ty: Type::Bool, span })
    }

    /// The key as a `str`. In a branch that a key of another type never takes,
    /// it is an empty text.
    pub(super) fn check_key_text(&mut self, args: &[Expr], span: Span) -> Result<TExpr, CompileError> {
        let [arg] = args else { return Err(self.err("E0318", span, "__qed_text expects 1 argument")) };
        let key = self.check_expr(arg)?;
        Ok(match key.ty {
            Type::Str => key,
            _ => TExpr { kind: TExprKind::StrLit(String::new()), ty: Type::Str, span },
        })
    }

    pub(super) fn check_key_equality(&mut self, args: &[Expr], span: Span) -> Result<TExpr, CompileError> {
        let [a, b] = args else { return Err(self.err("E0318", span, "__qed_eq expects 2 arguments")) };
        let a = self.check_expr(a)?;
        let b = self.check_expr_expected(b, Some(&a.ty))?;
        if a.ty != b.ty {
            let message = format!("key equality requires matching types, found '{}' and '{}'", a.ty, b.ty);
            return Err(self.err("E0301", args[1].span, message));
        }
        if a.ty == Type::Str {
            return self.key_helper("keys_equal_str", vec![a, b], Type::Bool, span);
        }
        if self.compares_content(&a.ty) {
            return Ok(self.same(BinOp::Eq, a, b, span));
        }
        let kind =
            TExprKind::Binary { op: BinOp::Eq, lhs: Box::new(a), rhs: Box::new(b), check_div_zero: false };
        Ok(TExpr { kind, ty: Type::Bool, span })
    }

    /// The function stands in the module of the key's type, its helpers in
    /// that of `Map`.
    fn key_helper(&self, name: &str, args: Vec<TExpr>, ty: Type, span: Span) -> Result<TExpr, CompileError> {
        if self.sigs[self.module.id].contains_key(name) {
            return self.local_helper_call(name, args, ty, span);
        }
        let map = self.struct_layouts.iter().find(|(_, layout)| layout.map_drop.is_some());
        let module = map.and_then(|(key, _)| module_id(key.split_once("::")?.0));
        let sig = module.and_then(|module| self.sigs[module].get(name));
        let missing = || self.err("E0317", span, format!("internal helper '{name}' is unavailable"));
        Ok(call(sig.ok_or_else(missing)?, args, span))
    }

    fn hash_body(&self, ty: &Type) -> String {
        if self.has_hash(ty) {
            return "return __qed_hash(value.hash());".to_string();
        }
        let part = |value: String, ty: &Type| match ty {
            Type::Str => format!("__qed_hash({value})"),
            ty if self.compares_content(ty) => format!("__qed_hash({value})"),
            _ => format!("({value} as int)"),
        };
        if let Type::Enum(key, _) = ty {
            let def = self.enums.values().find(|def| def.canonical_key == *key).expect("a checked enum");
            let name = self.source_name(key);
            let mut arms = String::new();
            for ((variant, tag), payload) in def.variants.iter().zip(&def.payloads) {
                match payload {
                    Some(ty) => write!(
                        arms,
                        "{name}.{variant}(x) => {{ return __qed_hash({} * {SPREAD} + {}); }} ",
                        tag + 1,
                        part("x".to_string(), ty)
                    ),
                    None => write!(arms, "{name}.{variant} => {{ return __qed_hash({}); }} ", tag + 1),
                }
                .unwrap();
            }
            return format!("match value {{ {arms}}}");
        }
        if let Some((elem, _)) = self.array_layout(ty) {
            let part = part("value[i]".to_string(), &elem);
            return format!("let h = 0; for i in 0..value.len {{ h = h * {SPREAD} + {part}; }} return __qed_hash(h);");
        }
        let Type::Struct(Some(module), symbol) = ty else { unreachable!("only values with parts are hashed here") };
        let layout = &self.struct_layouts[&format!("{module}::{symbol}")];
        let mut body = "let h = 0; ".to_string();
        for (name, ty, _) in &layout.fields {
            write!(body, "h = h * {SPREAD} + {}; ", part(format!("value.{name}"), ty)).unwrap();
        }
        body + "return __qed_hash(h);"
    }

    /// `fn hash(self) -> int` of the type itself comes first.
    fn has_hash(&self, ty: &Type) -> bool {
        self.key_method(ty, "hash", 1, &Type::Int)
    }

    fn key_method(&self, ty: &Type, name: &str, params: usize, returned: &Type) -> bool {
        let owner = match ty {
            Type::Struct(Some(module), symbol) => Some((module.as_str(), symbol.as_str())),
            Type::Enum(key, _) => key.split_once("::"),
            _ => None,
        };
        let sig = owner.and_then(|(module, symbol)| {
            self.sigs[module_id(module)?].get(&format!("__impl_{symbol}__{name}"))
        });
        sig.is_some_and(|sig| sig.params.len() == params && sig.return_type == *returned)
    }

    /// Why equal keys of the type could have different hashes.
    fn key_problem(&self, ty: &Type) -> Option<String> {
        if self.has_hash(ty) {
            return None;
        }
        if self.key_method(ty, "equals", 2, &Type::Bool) {
            return Some("it has its own 'equals', so it also needs `fn hash(self) -> int`".to_string());
        }
        match ty {
            Type::Int | Type::U8 | Type::Narrow(_) | Type::Bool | Type::Str => None,
            _ if closure_name(ty).is_some() => Some("a closure has no hash".to_string()),
            Type::Enum(key, _) => {
                let def = self.enums.values().find(|def| def.canonical_key == *key)?;
                def.payloads.iter().flatten().find_map(|payload| self.key_problem(payload))
            }
            array if self.array_layout(array).is_some() => self.key_problem(&self.array_layout(array)?.0),
            Type::Struct(Some(module), symbol) => {
                let layout = self.struct_layouts.get(&format!("{module}::{symbol}"))?;
                layout.fields.iter().find_map(|(name, ty, _)| {
                    let problem = self.key_problem(ty)?;
                    Some(if problem.starts_with("its field") { problem } else { format!("its field '{name}': {problem}") })
                })
            }
            ty if ty.is_float() => Some(format!("numbers of the type '{ty}' that look equal may differ")),
            other => Some(format!("a '{other}' has no hash")),
        }
    }
}
