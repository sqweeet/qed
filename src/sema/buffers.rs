//! Is `own data: *T` of a generic struct an array or one object?
//!
//! The declaration does not say it: `Bag<T>` keeps an array there and `Pair<A>`
//! an object. It matters only if `T` is a struct that owns memory. An object is
//! freed with everything it owns, while the elements of an array are up to the
//! code of the container.
//!
//! So the program decides. Nobody who makes no arrays of `T` has a pointer to
//! one, and then the field is an object. The memory pass does not depend on
//! this answer to be safe: only elements of buffers can be taken with `[i]`.
use std::collections::HashSet;

use crate::diagnostics::{CompileError, Span};
use crate::prover::walk::{each_stmt, parts, run_exprs};
use crate::syntax::ast::Type;
use crate::syntax::loader::Program;

use super::checker::clone::CLONE;
use super::ir::{CheckedProgram, RawArrays, StructLayout, TExpr, TExprKind, TFunction, TStmt};

/// Leaves only the arrays in `StructLayout::buffers`.
pub(super) fn find(program: &Program, checked: &mut CheckedProgram) -> Result<(), CompileError> {
    // The library keeps its arrays to itself. A program that takes the one of
    // a `Vec` names its field.
    let library: HashSet<String> = program
        .modules
        .iter()
        .filter(|m| m.path.parent().is_some_and(|dir| dir.ends_with("std")))
        .map(|m| format!("m{}", m.id))
        .collect();
    let mut arrays = Arrays { checked, elems: HashSet::new(), indexed: HashSet::new(), loops: HashSet::new() };
    for func in checked.functions.iter().chain(&checked.tests) {
        if func.key.split_once("::").is_some_and(|(module, _)| library.contains(module)) {
            continue;
        }
        arrays.loops.clear();
        each_stmt(&func.body, &mut |stmt| {
            let target = match stmt {
                TStmt::StoreIndex { base, elem_ty, is_slice: false, .. } => {
                    arrays.element(base, elem_ty);
                    Some(base)
                }
                // `for x in v` of a `Vec` goes over its array.
                TStmt::StoreLocal { slot, value, .. } if func.slot_names[*slot].starts_with("__qed_for_data") => {
                    arrays.loops.insert(*slot);
                    Some(value)
                }
                _ => None,
            };
            let target = target.filter(|base| arrays.is_library_array(base));
            run_exprs(stmt, &mut |expr| match (target, &expr.kind) {
                (Some(base), TExprKind::FieldLoad { base: list, .. }) if std::ptr::eq(base, expr) => arrays.visit(list),
                _ => arrays.visit(expr),
            });
        });
    }
    let (elems, indexed) = (arrays.elems, arrays.indexed);
    for layout in checked.struct_layouts.values_mut() {
        if is_library(layout) {
            continue;
        }
        let fields = &layout.fields;
        layout.buffers.retain(|at| {
            let field = fields.iter().find(|(_, _, offset)| offset == at);
            field.is_some_and(|(_, ty, _)| matches!(ty, Type::Pointer(elem) if elems.contains(&**elem) || indexed.contains(&**elem)))
        });
    }
    checked.raw_arrays = RawArrays { library, elems };
    check_clones(checked)
}

/// The function that the compiler writes for `.clone()` copies one object
/// behind a pointer. An array has more of them, and nobody knows how many.
fn check_clones(checked: &CheckedProgram) -> Result<(), CompileError> {
    let is_written = |func: &TFunction| func.key.split_once("::").is_some_and(|(_, name)| name.starts_with(CLONE));
    let of_array = |func: &TFunction| {
        let (_, _, ty) = func.params.first()?;
        let object = if let Type::Pointer(object) = ty { object } else { ty };
        let Type::Struct(Some(module), name) = object else { return None };
        let layout = checked.struct_layouts.get(&format!("{module}::{name}")).filter(|l| !is_library(l))?;
        let mut arrays = layout.fields.iter().filter(|(_, _, at)| layout.buffers.contains(at));
        arrays.find(|(_, ty, _)| matches!(ty, Type::Pointer(elem) if elem.is_owning_struct(&checked.struct_layouts)))
    };
    let Some((clone, (field, ty, _))) =
        checked.functions.iter().filter(|f| is_written(f)).find_map(|f| Some((f, of_array(f)?)))
    else {
        return Ok(());
    };
    let mut at = None;
    for func in checked.functions.iter().chain(&checked.tests).filter(|f| !is_written(f)) {
        each_stmt(&func.body, &mut |stmt| run_exprs(stmt, &mut |expr| find_call(expr, &clone.key, func, &mut at)));
    }
    let (func, span) = at.unwrap_or((clone, clone.span));
    let text = format!("a '{}' cannot be cloned: the field '{field}' of type '{ty}' does not know its length", clone.params[0].2);
    Err(CompileError::with_span("E0317", &func.file, &func.source, span, text)
        .with_hint("a slice `T[]` knows its length; or give the type around the pointer a method `fn clone(self)`"))
}

fn find_call<'a>(expr: &TExpr, key: &str, func: &'a TFunction, at: &mut Option<(&'a TFunction, Span)>) {
    if matches!(&expr.kind, TExprKind::Call { callee_key, .. } if callee_key == key) {
        at.get_or_insert((func, expr.span));
    }
    parts(expr, &mut |part| find_call(part, key, func, at));
}

/// `Vec` and `Map` know how many elements they have.
fn is_library(layout: &StructLayout) -> bool {
    layout.live_elems.is_some() || layout.map_drop.is_some()
}

struct Arrays<'a> {
    checked: &'a CheckedProgram,
    /// What the arrays of the program hold.
    elems: HashSet<Type>,
    /// What it reads or writes with `p[i]`. One object can be used like that.
    indexed: HashSet<Type>,
    /// The variables of the function that hold the array of a `Vec` in a loop.
    loops: HashSet<usize>,
}

impl Arrays<'_> {
    fn visit(&mut self, expr: &TExpr) {
        match &expr.kind {
            TExprKind::NewArray { elem_ty, .. } => self.add(elem_ty),
            TExprKind::Cast { to_ty: Type::Pointer(elem), .. } => self.add(elem),
            TExprKind::SlicePtr { .. } => self.pointee(&expr.ty),
            TExprKind::FieldLoad { .. } if self.is_library_array(expr) => self.pointee(&expr.ty),
            TExprKind::IndexLoad { base, index, elem_ty, is_slice: false, .. } => {
                // The copy for a method with `self: P` says nothing about arrays.
                // Nobody wrote its index, which has the place of the call.
                let is_copy = matches!(index.kind, TExprKind::IntLit(0)) && index.span == expr.span;
                if !is_copy {
                    self.element(base, elem_ty);
                }
                // `v[i]` of a `Vec` does not give its array to anybody.
                if let (true, TExprKind::FieldLoad { base: list, .. }) = (self.is_library_array(base), &base.kind) {
                    self.visit(list);
                    return self.visit(index);
                }
            }
            _ => {}
        }
        parts(expr, &mut |part| self.visit(part));
    }

    /// `base[i]` outside of the library.
    fn element(&mut self, base: &TExpr, elem: &Type) {
        if !self.is_library_array(base) {
            self.indexed.insert(elem.clone());
        }
    }

    fn pointee(&mut self, ty: &Type) {
        if let Type::Pointer(elem) = ty {
            self.add(elem);
        }
    }

    fn add(&mut self, elem: &Type) {
        self.elems.insert(elem.clone());
    }

    /// `v.data` of a `Vec`, or an array of a `Map`.
    fn is_library_array(&self, expr: &TExpr) -> bool {
        let (base, offset) = match &expr.kind {
            TExprKind::LoadLocal(slot) => return self.loops.contains(slot),
            TExprKind::FieldLoad { base, offset, .. } => (base, offset),
            _ => return false,
        };
        let object = if let Type::Pointer(object) = &base.ty { object } else { &base.ty };
        let Type::Struct(Some(module), name) = object else { return false };
        let layout = self.checked.struct_layouts.get(&format!("{module}::{name}"));
        layout.is_some_and(|l| is_library(l) && l.buffers.contains(offset))
    }
}
