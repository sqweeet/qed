//! `value.clone()`: a second value with memory of its own.
//!
//! Like the text of a value in `show.rs`, the copy is made by a function in QED
//! that the compiler writes: `return Row { city: value.city, n: value.n };`.
//! What a value does not own, such as a plain pointer, stays shared.
use std::fmt::Write;

use crate::diagnostics::{CompileError, Span};
use crate::sema::closures::closure_name;
use crate::sema::infer::{module_id, to_source, Written};
use crate::sema::ir::*;
use crate::sema::mono::mangle_type;
use crate::sema::FuncSig;
use crate::syntax::ast::*;

use super::show::home;
use super::typecall::call;
use super::FnChecker;

/// Starts the name of such a function.
pub(crate) const CLONE: &str = "__qed_clone_";

/// What a closure and a connection have in common.
const ONE_OWNER: &str = "has one owner";

impl<'a> FnChecker<'a> {
    /// None if the type has a method `clone` of its own, which comes first.
    pub(super) fn check_clone(&mut self, value: &TExpr, span: Span) -> Result<Option<TExpr>, CompileError> {
        let ty = value.ty.clone();
        // A copy of a container needs copies of exactly this type.
        let derived = [CLONE, "clone_vec", "clone_map"].iter().any(|name| self.function.starts_with(name));
        if self.own_clone(&ty).is_some_and(|sig| !derived || sig.return_type == ty) {
            return Ok(None);
        }
        if ty != Type::Str && !self.has_one_owner(&ty) {
            return Ok(Some(value.clone()));
        }
        if let Some(problem) = self.clone_problem(&ty, &mut Vec::new()) {
            let hint = match problem.ends_with(ONE_OWNER) {
                true => "move it to where it is needed, or share it behind a `Mutex`",
                false => "a slice `T[]` knows its length; or give the type around the pointer a method `fn clone(self)`",
            };
            return Err(self.err("E0317", span, format!("a '{ty}' cannot be cloned: {problem}")).with_hint(hint));
        }
        if ty == Type::Str && self.sigs[self.module.id].contains_key("clone_str_val") {
            return self.local_helper_call("clone_str_val", vec![value.clone()], ty, span).map(Some);
        }
        let module = home(&ty).unwrap_or(0);
        let source = to_source(&ty);
        let name = format!("{CLONE}{}", mangle_type(&source));
        let Some(sig) = self.sigs[module].get(&name) else {
            let text = format!("fn {name}(value: int) -> int {{ {} }}", self.clone_body(&ty));
            let written = Written { ty: source, typed: 1, returns: true, text };
            self.generics.written.borrow_mut().insert((module, name), written);
            // The next round has the function.
            let slot = self.alloc_anon_slot("__qed_clone", ty.clone());
            return Ok(Some(TExpr { kind: TExprKind::LoadLocal(slot), ty, span }));
        };
        Ok(Some(call(sig, vec![value.clone()], span)))
    }

    fn clone_body(&self, ty: &Type) -> String {
        if self.vec_layout(ty).is_some() {
            return "return clone_vec(value);".to_string();
        }
        if self.map_layout(ty).is_some() {
            return "return clone_map(value);".to_string();
        }
        match ty {
            Type::Str => "return value + \"\";".to_string(),
            Type::Slice(_) => "return value[..];".to_string(),
            Type::Enum(key, _) => self.clone_enum(key),
            Type::Pointer(object) => self.clone_object(object),
            object => format!("return {};", self.clone_fields(object, "value", None)),
        }
    }

    fn clone_enum(&self, key: &str) -> String {
        let def = self.enums.values().find(|def| def.canonical_key == key).expect("a checked enum");
        let name = self.source_name(key);
        let mut arms = String::new();
        for ((variant, _), payload) in def.variants.iter().zip(&def.payloads) {
            let (bind, copy) = match payload {
                Some(ty) => ("(x)", format!("({})", self.part("x", ty))),
                None => ("", String::new()),
            };
            write!(arms, "{name}.{variant}{bind} => {{ return {name}.{variant}{copy}; }} ").unwrap();
        }
        format!("match value {{ {arms}}}")
    }

    /// The nodes of a list are copied in a loop: a long one would not fit on
    /// the stack.
    fn clone_object(&self, object: &Type) -> String {
        const EMPTY: &str = "if value == null { return null; }";
        let layout = self.layout_of(object);
        let link = layout.fields.iter().rev().find(|(_, ty, at)| {
            layout.owned_fields.iter().any(|(owned, _)| owned == at)
                && matches!(ty, Type::Pointer(target) if **target == *object)
        });
        let Some((link, ..)) = link else {
            return format!("{EMPTY} return new {};", self.clone_fields(object, "value", None));
        };
        let node = |from: &str| self.clone_fields(object, from, Some(link));
        format!(
            "{EMPTY} let first = new {}; let last = first; let at = value.{link}; \
             while at != null {{ last.{link} = new {}; last = last.{link}; at = at.{link}; }} return first;",
            node("value"),
            node("at"),
        )
    }

    /// `Row { city: value.city, n: value.n }`. The field `empty` gets `null`.
    fn clone_fields(&self, object: &Type, from: &str, empty: Option<&str>) -> String {
        let Type::Struct(_, symbol) = object else { unreachable!("an object with fields") };
        let layout = self.layout_of(object);
        let fields = layout.fields.iter().map(|(name, ty, at)| {
            let owned = layout.owned_fields.iter().any(|(owned, _)| owned == at);
            let value = format!("{from}.{name}");
            match empty == Some(name) {
                true => format!("{name}: null"),
                false if owned => format!("{name}: {}", self.part(&value, ty)),
                false => format!("{name}: {value}"),
            }
        });
        format!("{symbol} {{ {} }}", fields.collect::<Vec<_>>().join(", "))
    }

    /// An owner copies a string by itself.
    fn part(&self, value: &str, ty: &Type) -> String {
        if self.has_one_owner(ty) { format!("{value}.clone()") } else { value.to_string() }
    }

    /// Why no copy of the type can be made.
    fn clone_problem(&self, ty: &Type, seen: &mut Vec<Type>) -> Option<String> {
        if closure_name(ty).is_some() {
            return Some(format!("a closure {ONE_OWNER}"));
        }
        if !self.has_one_owner(ty) || seen.contains(ty) || self.own_clone(ty).is_some_and(|sig| sig.return_type == *ty) {
            return None;
        }
        seen.push(ty.clone());
        if let Some(vec) = self.vec_layout(ty) {
            return self.clone_problem(&vec.elem, seen);
        }
        if let Some(map) = self.map_layout(ty) {
            return self.clone_problem(&map.key, seen).or_else(|| self.clone_problem(&map.value, seen));
        }
        let object = match ty {
            Type::Slice(_) => return self.clone_problem(ty.owned_elements(self.struct_layouts)?, seen),
            Type::Enum(key, _) => {
                let def = self.enums.values().find(|def| def.canonical_key == *key)?;
                return def.payloads.iter().flatten().find_map(|payload| self.clone_problem(payload, seen));
            }
            Type::Pointer(object) if object.is_value_struct() => {
                // A copy would end the same thread or connection again.
                if self.layout_of(object).release.is_some() {
                    return Some(format!("a handle {ONE_OWNER}"));
                }
                object
            }
            Type::Pointer(_) => return Some(format!("a '{ty}' does not know how many elements it leads to")),
            object => object,
        };
        let layout = self.layout_of(object);
        layout.owned_fields.iter().find_map(|(at, ty)| {
            let problem = self.clone_problem(ty, seen)?;
            let (name, ..) = layout.fields.iter().find(|(_, _, offset)| offset == at)?;
            Some(if problem.starts_with("its field") { problem } else { format!("its field '{name}': {problem}") })
        })
    }

    fn own_clone(&self, ty: &Type) -> Option<&'a FuncSig> {
        let (module, symbol) = match ty {
            Type::Pointer(object) if object.is_value_struct() => return self.own_clone(object),
            Type::Struct(Some(module), symbol) => (module.as_str(), symbol.as_str()),
            Type::Enum(key, _) => key.split_once("::")?,
            _ => return None,
        };
        let sig = self.sigs[module_id(module)?].get(&format!("__impl_{symbol}__clone"))?;
        sig.params.first().is_some_and(|(name, _)| name == "self").then_some(sig)
    }

    fn layout_of(&self, object: &Type) -> &'a StructLayout {
        let Type::Struct(Some(module), symbol) = object else { unreachable!("a struct with a module") };
        &self.struct_layouts[&format!("{module}::{symbol}")]
    }
}
