//! What the prover trusts the standard library with. Its code fills memory
//! before it hands any of it out, and a pointer that it keeps as a `ptr` comes
//! back with its own type. So its zeroed arrays and its casts say nothing about
//! the values that a program gets, unless the program goes around it: it reads
//! the memory of a container itself, or hands in a `ptr` of its own.
use std::collections::HashMap as Table;

use crate::sema::ir::{StructLayout, TExprKind, TFuncRef, TFunction};
use crate::syntax::ast::Type;

use super::hash::HashSet;
use super::walk::{each_expr, each_stmt, own_exprs};

type Layouts = Table<String, StructLayout>;

/// `Vec`, `Map` and `Set`: their memory has room for more than they hold.
pub(super) fn has_room(ty: &Type, layouts: &Layouts) -> bool {
    layout_of(ty.pointee(), layouts).is_some_and(|layout| layout.sealed.is_some())
}

/// Every type in the result of a library function that got a `ptr` from the
/// program: `thread.receive<Color>(p, false)` reads whatever `p` leads to.
pub(super) fn raw_results(
    functions: &[TFunction], tests: &[TFunction], registry: &Table<String, TFuncRef>, layouts: &Layouts,
) -> HashSet<Type> {
    let library: HashSet<&str> = functions.iter().filter(|func| func.is_library).map(|func| func.key.as_str()).collect();
    let mut work = Vec::new();
    for func in functions.iter().chain(tests).filter(|func| !func.is_library) {
        each_stmt(&func.body, &mut |stmt| own_exprs(stmt, &mut |e| each_expr(e, &mut |e| {
            let TExprKind::Call { callee_key, .. } = &e.kind else { return };
            let callee = registry.get(callee_key).filter(|_| library.contains(callee_key.as_str()));
            if let Some(callee) = callee.filter(|callee| callee.param_types.contains(&Type::Ptr)) {
                work.push(callee.return_type.clone());
            }
        })));
    }
    let mut found = HashSet::default();
    while let Some(ty) = work.pop() {
        if !found.insert(ty.clone()) {
            continue;
        }
        if let Type::Pointer(inner) | Type::Slice(inner) = &ty {
            work.push((**inner).clone());
        }
        if let Some(layout) = layout_of(&ty, layouts) {
            work.extend(layout.fields.iter().map(|(_, ty, _)| ty.clone()));
            work.extend(layout.enum_variants.iter().filter_map(|(_, payload)| payload.clone()));
        }
    }
    found
}

pub(super) fn layout_of<'a>(ty: &Type, layouts: &'a Layouts) -> Option<&'a StructLayout> {
    match ty {
        Type::Enum(key, _) => layouts.get(key),
        Type::Struct(Some(module), name) => layouts.get(&format!("{module}::{name}")),
        _ => None,
    }
}
