//! The function values whose code nobody can name: C may have made them, or a
//! cast made them from something else.
//!
//! C may write whatever its arguments and results lead to, now or in a later
//! call, and the parameters and results of its callbacks. A cast hides what a
//! pointer leads to, so both its types count, whether C gets the pointer or
//! not. The code of `std` and the C functions it declares are trusted, but its
//! casts tell what C finds behind a `ptr` that it gets from the program.
use std::collections::{HashMap, HashSet};

use crate::prover::conversions;
use crate::prover::walk::{each_expr, each_stmt, run_exprs};
use crate::sema::ir::{CheckedProgram, StructLayout, TExpr, TExprKind, TFuncRef, TFunction};
use crate::syntax::ast::Type;

use super::program::in_library;

/// The types of these values. Every other value of a function type is one of
/// the functions that the program names.
pub(super) fn unknown_functions(checked: &CheckedProgram, library: &HashSet<String>) -> HashSet<Type> {
    let registry = &checked.func_registry;
    let mut open = Open { layouts: &checked.struct_layouts, seen: HashSet::new() };
    for (_, f) in registry.iter().filter(|(key, f)| f.is_extern && !in_library(library, key)) {
        open.reach(&f.return_type);
        f.param_types.iter().for_each(|ty| open.pass(ty));
    }
    let (std, own): (Vec<_>, Vec<_>) =
        checked.functions.iter().chain(&checked.tests).partition(|f| in_library(library, &f.key));
    let mut casts = casts_in(&own, registry);
    let mut look = |e: &TExpr| match &e.kind {
        TExprKind::Cast { from_ty, to_ty, .. } if from_ty != to_ty && holds_value(from_ty) => {
            casts.push((from_ty.clone(), to_ty.clone()));
        }
        // What stands behind `...` has no declared type.
        TExprKind::Call { callee_key, args, .. } => {
            if let Some(f) = registry.get(callee_key).filter(|f| f.variadic) {
                args.iter().skip(f.param_types.len()).for_each(|arg| open.pass(&arg.ty));
            }
        }
        _ => {}
    };
    for f in own {
        f.requires.iter().chain(&f.ensures).for_each(|c| each_expr(&c.expr, &mut look));
        each_stmt(&f.body, &mut |stmt| run_exprs(stmt, &mut |e| each_expr(e, &mut look)));
    }
    // The handles of `std.thread` hide their value behind a `ptr`. C that gets
    // one gets the value.
    if open.seen.contains(&Type::Ptr) {
        casts.extend(casts_in(&std, registry));
    }
    for (from, to) in casts {
        // A function that becomes a `ptr` stays what it is.
        open.pass(&from);
        open.reach(&to);
    }
    open.seen.retain(|ty| matches!(ty, Type::Fn { .. }));
    open.seen
}

/// The types before and after each cast, written or not, outside of contracts.
fn casts_in(functions: &[&TFunction], registry: &HashMap<String, TFuncRef>) -> Vec<(Type, Type)> {
    let mut casts = Vec::new();
    conversions(functions.iter().copied(), registry, &mut |from, to| {
        if from != to && holds_value(from) {
            casts.push((from.clone(), to.clone()));
        }
    });
    casts
}

/// `null` leads nowhere, and `void` is what a variable without a value gets.
fn holds_value(ty: &Type) -> bool {
    !matches!(ty, Type::Null | Type::Void)
}

/// The types of the values that C or a cast may have made.
struct Open<'a> {
    layouts: &'a HashMap<String, StructLayout>,
    seen: HashSet<Type>,
}

impl Open<'_> {
    /// C gets the value. It cannot replace a function that it gets, but it can
    /// call it with its own arguments and change what it returns.
    fn pass(&mut self, ty: &Type) {
        match ty {
            Type::Fn { params, ret } => params.iter().chain([&**ret]).for_each(|ty| self.reach(ty)),
            _ => self.reach(ty),
        }
    }

    fn reach(&mut self, ty: &Type) {
        let mut work = vec![ty.clone()];
        while let Some(ty) = work.pop() {
            if self.seen.contains(&ty) {
                continue;
            }
            let layout = match &ty {
                Type::Pointer(inner) | Type::Slice(inner) => {
                    work.push((**inner).clone());
                    None
                }
                Type::Fn { params, ret } => {
                    work.extend(params.iter().chain([&**ret]).cloned());
                    None
                }
                Type::Struct(Some(module), name) => self.layouts.get(&format!("{module}::{name}")),
                Type::Enum(key, _) => self.layouts.get(key),
                _ => None,
            };
            if let Some(layout) = layout {
                work.extend(layout.fields.iter().map(|(_, ty, _)| ty.clone()));
                work.extend(layout.enum_variants.iter().filter_map(|(_, payload)| payload.clone()));
            }
            self.seen.insert(ty);
        }
    }
}
