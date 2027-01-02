//! `==` for structs, enums with payloads and slices.
//!
//! Like the text of a value in `show.rs`, the comparison is a function in QED
//! that the compiler writes: `return a.x == b.x && a.name == b.name;`. Pointers
//! are equal if they lead to the same object.
use std::fmt::Write;

use crate::diagnostics::Span;
use crate::sema::infer::{module_id, to_source, Written};
use crate::sema::ir::*;
use crate::sema::mono::mangle_type;
use crate::syntax::ast::*;

use super::show::home;
use super::typecall::call;
use super::FnChecker;

/// Starts the name of such a function.
pub(crate) const SAME: &str = "__qed_same_";

impl FnChecker<'_> {
    /// Does `==` look into values of this type?
    pub(super) fn compares_content(&self, ty: &Type) -> bool {
        matches!(ty, Type::Slice(_)) || ty.is_value_aggregate(self.struct_layouts)
    }

    pub(super) fn same(&mut self, op: BinOp, a: TExpr, b: TExpr, span: Span) -> TExpr {
        let ty = a.ty.clone();
        let module = home(&ty).unwrap_or(0);
        let source = to_source(&ty);
        let name = format!("{SAME}{}", mangle_type(&source));
        let equal = match self.sigs[module].get(&name) {
            Some(sig) => call(sig, vec![a, b], span),
            None => {
                let text = format!("fn {name}(a: int, b: int) -> bool {{ {} }}", self.same_body(&ty));
                self.generics.written.borrow_mut().insert((module, name), Written { ty: source, typed: 2, returns: false, text });
                TExpr { kind: TExprKind::BoolLit(true), ty: Type::Bool, span }
            }
        };
        if op == BinOp::Eq {
            return equal;
        }
        TExpr { kind: TExprKind::Unary { op: UnaryOp::Not, expr: Box::new(equal) }, ty: Type::Bool, span }
    }

    fn same_body(&self, ty: &Type) -> String {
        match ty {
            Type::Slice(_) => "if a.len != b.len { return false; } \
                 for i in 0..a.len { if i < b.len && a[i] != b[i] { return false; } } return true;"
                .to_string(),
            Type::Enum(key, _) => {
                let (module, symbol) = key.split_once("::").expect("a type with its module");
                if self.has_equals(module, symbol, ty) {
                    return "return a.equals(b);".to_string();
                }
                let def = self.enums.values().find(|def| def.canonical_key == *key).expect("a checked enum");
                let name = self.source_name(key);
                let mut body = String::new();
                let any = |((variant, _), payload): (&(String, i64), &Option<Type>)| {
                    format!("{name}.{variant}{}", if payload.is_some() { "(_)" } else { "" })
                };
                for ((variant, _), payload) in def.variants.iter().zip(&def.payloads) {
                    let (bind, other, result) = match payload {
                        Some(_) => ("(x)", "(y)", "x == y"),
                        None => ("", "", "true"),
                    };
                    let rest = match def.variants.len() {
                        1 => String::new(),
                        // Names them all, so an empty value does not pass for another variant.
                        _ if def.can_be_empty() => {
                            let others = def.variants.iter().zip(&def.payloads).filter(|((other, _), _)| other != variant);
                            format!("{} => {{ return false; }}", others.map(any).collect::<Vec<_>>().join(" | "))
                        }
                        _ => "_ => { return false; }".to_string(),
                    };
                    write!(
                        body,
                        "{name}.{variant}{bind} => {{ match b {{ {name}.{variant}{other} => {{ return {result}; }} {rest} }} }} "
                    )
                    .unwrap();
                }
                format!("match a {{ {body}}}")
            }
            array if self.array_layout(array).is_some() => {
                "for i in 0..a.len { if a[i] != b[i] { return false; } } return true;".to_string()
            }
            Type::Struct(Some(module), symbol) => {
                if self.has_equals(module, symbol, ty) {
                    return "return a.equals(b);".to_string();
                }
                let layout = &self.struct_layouts[&format!("{module}::{symbol}")];
                let fields: Vec<_> = layout.fields.iter().map(|(name, ..)| format!("a.{name} == b.{name}")).collect();
                match fields.is_empty() {
                    true => "return true;".to_string(),
                    false => format!("return {};", fields.join(" && ")),
                }
            }
            _ => unreachable!("only values with parts are compared here"),
        }
    }

    /// `fn equals(self, other: T) -> bool` of the type itself comes first.
    fn has_equals(&self, module: &str, symbol: &str, ty: &Type) -> bool {
        let own = module_id(module).and_then(|id| self.sigs[id].get(&format!("__impl_{symbol}__equals")));
        own.is_some_and(|sig| {
            sig.return_type == Type::Bool && matches!(&sig.params[..], [_, (_, other)] if other == ty)
        })
    }
}
