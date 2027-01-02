//! Which objects reuse the memory of freed ones.
//!
//! `malloc` and `free` take most of the time of a program that builds trees or
//! lists. So the drop of a small struct puts its block in a list, and the next
//! `new` of that size takes it from there. The lists hold at most 1 MB per size.
//!
//! Every block comes from `malloc`, hence C may still free any object. What must
//! not happen is that a block which is too small gets into a list. A `*T` leads
//! to a block of another size only if it was cast or points into an array or
//! another object. The drops of such a `T` go to `free` as before.
//!
//! Only structs that others hold (a `*T` in a field, a list or an enum) take
//! part. C knows that the result of `malloc` has no other pointer to it, until
//! the program stores it. A list of freed objects is such a store, so a loop
//! over a `Vec` would read its length and data again at every step.
//!
//! The lists have no lock. A program that may run threads gets none, and a build
//! with `-g` or `--no-opt` neither, so memory tools see every `free` there.
use std::collections::{HashMap, HashSet};

use crate::prover::conversions;
use crate::prover::walk::{contracts, each_expr, each_stmt, own_exprs};
use crate::sema::ir::{CheckedProgram, StructLayout, TExpr, TExprKind};
use crate::syntax::ast::Type;

const TEXT: &str = include_str!("pool.h");
/// `lists` declares or defines `qed_pools`.
pub(super) fn text(lists: &str) -> String {
    TEXT.replace("QED_POOLS;", lists)
}
/// Does C text use the lists? A string literal is one word.
pub(super) fn is_used(c: &str) -> bool {
    super::units::words(c).any(|(word, _)| word == "qed_pools" || word == "qed_empty_pools")
}
pub(super) const LISTS: &str = "Pool qed_pools[7]";
const SIZES: std::ops::RangeInclusive<usize> = 16..=64;

/// The structs whose blocks go through the lists.
#[derive(Default)]
pub struct Pooled(HashSet<Type>);

impl Pooled {
    /// Looks at the program before the optimizer, which may drop a cast.
    pub fn find(program: &CheckedProgram, allowed: bool) -> Self {
        let mut found = Finder { made: HashSet::new(), excluded: HashSet::new(), any_cast: false };
        if !allowed {
            return Self::default();
        }
        let functions = || program.functions.iter().chain(&program.tests);
        for function in functions() {
            each_stmt(&function.body, &mut |stmt| {
                contracts(stmt).iter().for_each(|c| each_expr(&c.expr, &mut |e| found.expr(e)));
                own_exprs(stmt, &mut |e| each_expr(e, &mut |e| found.expr(e)));
            });
            let library = function.key.split_once("::").is_some_and(|(m, _)| program.raw_arrays.library.contains(m));
            let one = std::iter::once(function);
            conversions(one, &program.func_registry, &mut |from, to, _| found.conversion(from, to, library));
        }
        if found.any_cast {
            return Self::default();
        }
        let held = held(&program.struct_layouts);
        found.made.retain(|ty| {
            let size = ty.size_bytes_with(&program.struct_layouts);
            held.contains(ty) && !found.excluded.contains(ty) && SIZES.contains(&size) && size % 8 == 0
        });
        Self(found.made)
    }

    pub(super) fn any(&self) -> bool {
        !self.0.is_empty()
    }

    /// The size of the objects behind a pointer of type `ty`.
    pub(super) fn size(&self, ty: &Type, layouts: &HashMap<String, StructLayout>) -> Option<usize> {
        match ty {
            Type::Pointer(object) if self.0.contains(&**object) => Some(object.size_bytes_with(layouts)),
            _ => None,
        }
    }

    /// What `main` does last.
    pub(super) fn end(&self) -> &'static str {
        if self.any() { "qed_empty_pools(); " } else { "" }
    }
}

/// What the pointers inside structs, lists and enums lead to.
fn held(layouts: &HashMap<String, StructLayout>) -> HashSet<Type> {
    let mut held = HashSet::new();
    for layout in layouts.values() {
        let fields = layout.fields.iter().map(|(_, ty, _)| ty);
        for mut ty in fields.chain(layout.enum_variants.iter().filter_map(|(_, ty)| ty.as_ref())) {
            while let Type::Pointer(inner) | Type::Slice(inner) = ty {
                if matches!(ty, Type::Pointer(_)) {
                    held.insert((**inner).clone());
                }
                ty = inner;
            }
        }
    }
    held
}

fn pool(size: usize) -> String {
    format!("&qed_pools[{}]", (size - SIZES.start()) / 8)
}

pub(super) fn take(size: usize, filled: bool) -> String {
    let name = if filled { "qed_take" } else { "qed_take_zeroed" };
    format!("{name}({}, {size})", pool(size))
}

pub(super) fn give(name: &str, size: usize) -> String {
    format!("qed_give({}, {name}, {size});", pool(size))
}

struct Finder {
    made: HashSet<Type>,
    excluded: HashSet<Type>,
    /// The program itself turned a pointer into one of another type. It may
    /// view a field that holds one kind of pointer as another kind.
    any_cast: bool,
}

impl Finder {
    fn expr(&mut self, e: &TExpr) {
        match &e.kind {
            TExprKind::NewStruct { arena_slot: None, .. } => {
                if let Type::Pointer(object) = &e.ty {
                    if matches!(**object, Type::Struct(Some(_), _)) {
                        self.made.insert((**object).clone());
                    }
                }
            }
            TExprKind::NewArray { elem_ty, .. }
            | TExprKind::MakeSlice { elem_ty, .. }
            | TExprKind::ArrayLit { elem_ty, .. } => {
                self.excluded.insert(elem_ty.clone());
            }
            _ => {}
        }
    }

    fn conversion(&mut self, from: &Type, to: &Type, library: bool) {
        if from == to || *from == Type::Null {
            return;
        }
        match to {
            Type::Pointer(object) => {
                self.excluded.insert((**object).clone());
                let place = **object == *from;
                let bytes = **object == Type::U8;
                self.any_cast |= !place && !bytes && !library;
            }
            Type::Fn { .. } => self.any_cast |= !library,
            _ => {}
        }
    }
}
