//! Values of an interface: `let shape: Shape = circle;`. The type `Shape` is an
//! enum, see `interface.rs`, and the conversion makes one of its variants.
use crate::diagnostics::{CompileError, Span};
use crate::sema::interface::dispatch::NOBODY;
use crate::sema::ir::*;
use crate::syntax::ast::Type;

use super::FnChecker;

impl FnChecker<'_> {
    pub(super) fn interface_of(&self, ty: &Type) -> Option<&EnumDef> {
        let Type::Enum(key, _) = ty else { return None };
        self.find_enum_def_by_key(key).filter(|def| def.is_interface)
    }

    /// `value` as a value of the interface, if `want` is one that its type has.
    pub(super) fn to_interface(&self, value: TExpr, want: &Type) -> TExpr {
        let Some(def) = self.interface_of(want) else { return value };
        let Some(at) = def.payloads.iter().position(|ty| ty.as_ref() == Some(&value.ty)) else { return value };
        if def.variants[at].0 == NOBODY {
            return value;
        }
        let span = value.span;
        let tag = TExpr { kind: TExprKind::IntLit(def.variants[at].1), ty: Type::Int, span };
        let field_inits = vec![(0, Type::Int, tag), (8, value.ty.clone(), value)];
        let size_bytes = self.struct_layouts.get(&def.canonical_key).map_or(16, |l| l.size_bytes);
        let kind = TExprKind::NewStruct { struct_key: def.canonical_key.clone(), size_bytes, field_inits, arena_slot: None };
        TExpr { kind, ty: want.clone(), span }
    }

    /// `show(circle)` only borrows the circle, as with any other parameter that
    /// is not `own`. A cast to the same type marks the loan for the analyzer.
    pub(super) fn lend_to_interface(&self, value: &mut TExpr) {
        if self.interface_of(&value.ty).is_none() {
            return;
        }
        let TExprKind::NewStruct { field_inits, .. } = &mut value.kind else { return };
        let Some((_, ty, object)) = field_inits.last_mut() else { return };
        if matches!(object.kind, TExprKind::LoadLocal(_)) {
            let kind = TExprKind::Cast { expr: Box::new(object.clone()), from_ty: ty.clone(), to_ty: ty.clone() };
            *object = TExpr { kind, ty: ty.clone(), span: object.span };
        }
    }

    pub(super) fn interface_hint(&self, want: &Type, found: &Type) -> Option<String> {
        let def = self.interface_of(want)?;
        let name = &def.display_name;
        let heap = Type::Pointer(Box::new(found.clone()));
        if def.payloads.iter().any(|ty| ty.as_ref() == Some(&heap)) {
            return Some(format!("a value of an interface holds an object: create it with `new {} {{ ... }}`", self.short(found)));
        }
        let object = found.pointee();
        if self.generics.is_generic_type(object) {
            return Some(format!(
                "a generic type like '{object}' works only through a bound: `fn show<T: {name}>(value: T)`. \
                 To store it as '{name}', put it into a plain struct that has the interface"
            ));
        }
        match object {
            Type::Struct(..) | Type::Enum(..) => {
                Some(format!("write `impl {name} for {} {{ ... }}` next to the type", self.short(object)))
            }
            Type::Null => Some(format!("a value of an interface is never null: use `Option<{name}>`")),
            _ => Some(format!("only structs and enums have the interface '{name}'")),
        }
    }

    fn short(&self, ty: &Type) -> String {
        match ty {
            Type::Struct(_, name) | Type::Enum(_, name) => name.clone(),
            other => other.to_string(),
        }
    }

    /// The variants belong to the compiler.
    pub(super) fn no_variants_error(&self, def: &EnumDef, span: Span) -> CompileError {
        self.err("E0327", span, format!("'{}' is an interface: its values have no variants", def.display_name))
            .with_hint("declare a method in the interface that tells the difference")
    }
}
