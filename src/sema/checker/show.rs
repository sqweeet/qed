//! Text of structs, enums and containers in `print` and format strings.
//!
//! For each printed type the compiler writes a function in QED, for instance
//! `if value == null { return "null"; } return f"P {{ x: {value.x:?} }}";`.
//! It joins the module of the type in the next round of the expansion.
use std::fmt::Write;

use crate::diagnostics::{CompileError, Span};
use crate::sema::closures::closure_name;
use crate::sema::infer::{module_id, to_source, Written};
use crate::sema::ir::*;
use crate::sema::mono::mangle_type;
use crate::syntax::ast::*;

use super::typecall::call;
use super::FnChecker;

/// Starts the name of such a function. `depth` counts down in it, so a chain
/// of objects ends with `...`.
pub(crate) const SHOW: &str = "__qed_show_";
const MAX_DEPTH: i64 = 100;

impl FnChecker<'_> {
    /// Does the runtime print this type itself?
    pub(super) fn prints_itself(&self, ty: &Type) -> bool {
        match ty {
            Type::Slice(elem) => !matches!(**elem, Type::Slice(_)) && self.prints_itself(elem),
            Type::Pointer(target) => !target.is_value_struct(),
            Type::Enum(..) => false,
            other => !other.is_value_struct(),
        }
    }

    pub(super) fn show(&mut self, value: TExpr, span: Span) -> Result<TExpr, CompileError> {
        if self.prints_itself(&value.ty) {
            return Ok(value);
        }
        let module = home(&value.ty).expect("the runtime prints the types without a module");
        let source = to_source(&value.ty);
        let name = format!("{SHOW}{}", mangle_type(&source));
        let Some(sig) = self.sigs[module].get(&name) else {
            let body = self.show_body(&value.ty);
            let text = format!("fn {name}(value: int, depth: int) -> str {{ {body} }}");
            self.generics.written.borrow_mut().insert((module, name), Written { ty: source, typed: 1, returns: false, text });
            return Ok(TExpr { kind: TExprKind::StrLit(String::new()), ty: Type::Str, span });
        };
        let expr = |kind| Expr { kind, span };
        let depth = if self.function.starts_with(SHOW) {
            let depth = Box::new(expr(ExprKind::Var("depth".to_string())));
            ExprKind::Binary { op: BinOp::Sub, lhs: depth, rhs: Box::new(expr(ExprKind::IntLit(1))) }
        } else {
            ExprKind::IntLit(MAX_DEPTH)
        };
        let depth = self.check_expr(&expr(depth))?;
        Ok(call(sig, vec![value, depth], span))
    }

    fn show_body(&self, ty: &Type) -> String {
        const DEEP: &str = "if depth <= 0 { return \"...\"; }";
        if self.map_layout(ty).is_some() {
            return entries("value", "{k:?}: {v:?}");
        }
        if let Some(vec) = self.vec_layout(ty) {
            let start = "if value == null { return \"null\"; } if value.len <= 0 { return \"[]\"; }";
            if self.prints_itself(&Type::Slice(Box::new(vec.elem))) {
                return format!("{start} return f\"{{value[..]}}\";");
            }
            return format!("{start} {DEEP} {}", elements("i < value.len"));
        }
        match ty {
            _ if closure_name(ty).is_some() => "return \"closure\";".to_string(),
            Type::Slice(_) => format!("{DEEP} {}", elements("true")),
            Type::Enum(key, _) => self.show_enum(key, DEEP),
            Type::Pointer(object) => {
                format!("if value == null {{ return \"null\"; }} {DEEP} {}", self.show_struct(object))
            }
            array if self.array_layout(array).is_some() => format!("{DEEP} {}", elements("true")),
            object => self.show_struct(object),
        }
    }

    fn show_enum(&self, key: &str, deep: &str) -> String {
        let def = self.enums.values().find(|def| def.canonical_key == key).expect("a checked enum");
        let name = self.source_name(key);
        if key.split_once("::").is_some_and(|(module, symbol)| self.has_to_str(module, symbol)) {
            return "return value.to_str();".to_string();
        }
        let mut body = String::new();
        if !def.is_data {
            for (variant, tag) in &def.variants {
                write!(body, "if value as int == {tag} {{ return \"{variant}\"; }} ").unwrap();
            }
            return format!("{body}return \"{name}(?)\";");
        }
        for ((variant, _), payload) in def.variants.iter().zip(&def.payloads) {
            let arm = match payload {
                // An interface shows its object.
                Some(_) if def.is_interface => format!("{name}.{variant}(x) => {{ return f\"{{x:?}}\"; }} "),
                Some(_) => format!("{name}.{variant}(x) => {{ return f\"{variant}({{x:?}})\"; }} "),
                None => format!("{name}.{variant} => {{ return \"{variant}\"; }} "),
            };
            body.push_str(&arm);
        }
        if def.can_be_empty() {
            // The prover takes this arm away where no value is empty.
            write!(body, "_ => {{ return \"{name}(?)\"; }} ").unwrap();
        }
        format!("{deep} match value {{ {body}}}")
    }

    fn show_struct(&self, object: &Type) -> String {
        let Type::Struct(Some(module), symbol) = object else { unreachable!("a struct with a module") };
        let key = format!("{module}::{symbol}");
        let name = self.source_name(&key);
        if self.has_to_str(module, symbol) {
            return "return value.to_str();".to_string();
        }
        let layout = &self.struct_layouts[&key];
        if let [(field, ty, _), _] = &layout.fields[..] {
            if name == "Set" && self.map_layout(ty).is_some() {
                return entries(&format!("value.{field}"), "{k:?}");
            }
        }
        if name.starts_with(TUPLE) {
            let parts: Vec<_> = layout.fields.iter().map(|(field, ..)| format!("{{value.{field}:?}}")).collect();
            return format!("return f\"({})\";", parts.join(", "));
        }
        let mut before = String::new();
        let mut fields = Vec::new();
        for (field, ty, offset) in &layout.fields {
            let owned = layout.owned_fields.iter().any(|(at, _)| at == offset);
            fields.push(match ty {
                // Another object may lead back to this one.
                Type::Pointer(target) if !owned && target.is_value_struct() => {
                    let shown = self.shown(target);
                    write!(before, "let r{offset} = \"*{shown}\"; if value.{field} == null {{ r{offset} = \"null\"; }} ")
                        .unwrap();
                    format!("{field}: {{r{offset}}}")
                }
                Type::Slice(elem) if matches!(&**elem, Type::Pointer(target) if target.is_value_struct()) => {
                    format!("{field}: {}[{{value.{field}.len}}]", self.shown(elem))
                }
                _ => format!("{field}: {{value.{field}:?}}"),
            });
        }
        if fields.is_empty() {
            return format!("return \"{name} {{}}\";");
        }
        format!("{before}return f\"{name} {{{{ {} }}}}\";", fields.join(", "))
    }

    /// `fn to_str(self) -> str` of the type itself comes first.
    fn has_to_str(&self, module: &str, symbol: &str) -> bool {
        let own = module_id(module).and_then(|id| self.sigs[id].get(&format!("__impl_{symbol}__to_str")));
        own.is_some_and(|sig| sig.params.len() == 1 && sig.return_type == Type::Str)
    }

    /// The name in the source: `Vec` for `m1::Vec__int`.
    pub(super) fn source_name(&self, key: &str) -> String {
        let (module, symbol) = key.split_once("::").expect("a type with its module");
        let instance = module_id(module).and_then(|id| self.generics.instances.get(&(id, symbol.to_string())));
        instance.map_or(symbol, |(template, _)| template).to_string()
    }

    fn shown(&self, ty: &Type) -> String {
        match ty {
            Type::Pointer(target) => format!("*{}", self.shown(target)),
            Type::Struct(Some(module), symbol) => self.source_name(&format!("{module}::{symbol}")),
            other => other.to_string(),
        }
    }
}

/// `[a, b]` for the elements of a slice or a `Vec`.
fn elements(guard: &str) -> String {
    format!(
        "let parts = make str[value.len]; \
         for i in 0..parts.len {{ if {guard} {{ parts[i] = f\"{{value[i]:?}}\"; }} }} \
         return f\"[{{parts:,}}]\";"
    )
}

/// `{a: 1, b: 2}` for the entries of a map.
fn entries(map: &str, entry: &str) -> String {
    format!(
        "if value == null {{ return \"null\"; }} if value.len <= 0 {{ return \"{{}}\"; }} \
         if depth <= 0 {{ return \"...\"; }} \
         let parts = make str[value.len]; let at = 0; \
         for k, v in {map} {{ if at >= 0 && at < parts.len {{ parts[at] = f\"{entry}\"; }} at += 1; }} \
         return f\"{{{{{{parts:,}}}}}}\";"
    )
}

/// The module of the struct or enum inside of the type.
pub(super) fn home(ty: &Type) -> Option<usize> {
    match ty {
        Type::Pointer(inner) | Type::Slice(inner) => home(inner),
        Type::Struct(Some(module), _) => module_id(module),
        Type::Enum(key, _) => module_id(key.split_once("::")?.0),
        // Slices of slices of plain values.
        _ => Some(0),
    }
}
