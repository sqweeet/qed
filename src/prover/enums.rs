//! Which enums can hold a number that is none of their variants. A cast from
//! `int` has to prove its value, except in a contract. Zeroed storage, a place
//! that `move` emptied, C code and pointers with two types can put any number
//! into a variable, and nothing proves these.
use std::collections::HashMap as Table;

use crate::sema::ir::{StructLayout, TContract, TExpr, TExprKind, TFuncRef, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::hash::HashSet;
use super::linear::{Form, LinExpr};
use super::walk::{each_expr, each_stmt, own_exprs};

pub(super) struct Enums<'a> {
    layouts: &'a Table<String, StructLayout>,
    /// The sorted numbers of every enum without payloads.
    tags: &'a Table<String, Vec<i64>>,
    open: HashSet<&'a str>,
}

impl<'a> Enums<'a> {
    pub(super) fn new(layouts: &'a Table<String, StructLayout>, tags: &'a Table<String, Vec<i64>>) -> Self {
        Self { layouts, tags, open: HashSet::default() }
    }

    /// A match without `_` on this type needs a check in its last arm.
    pub(super) fn is_open(&self, ty: &Type) -> bool {
        matches!(ty, Type::Enum(key, _) if self.open.contains(key.as_str()))
    }

    /// The number of the first variant, if the type is a plain enum.
    pub(super) fn first(&self, key: &str) -> Option<i64> {
        self.tags.get(key)?.first().copied()
    }

    pub(super) fn contains(&self, key: &str, value: i64) -> bool {
        self.tags.get(key).is_none_or(|tags| tags.contains(&value))
    }

    /// The value is one of the variants. `None` if the type is no plain enum.
    pub(super) fn is_variant(&self, ty: &Type, value: Option<&LinExpr>) -> Option<Form> {
        let Type::Enum(key, _) = ty else { return None };
        let tags = self.tags.get(key)?;
        let Some(value) = value else { return Some(Form::Opaque) };
        let mut ranges: Vec<(i64, i64)> = Vec::new();
        for &tag in tags {
            match ranges.last_mut() {
                Some((_, last)) if last.checked_add(1) == Some(tag) => *last = tag,
                _ => ranges.push((tag, tag)),
            }
        }
        let bound = |n: i64| LinExpr::constant(n as i128);
        Some(ranges.into_iter().fold(Form::False, |any, (first, last)| {
            Form::or(any, Form::and(Form::le(&bound(first), value), Form::le(value, &bound(last))))
        }))
    }

    /// Storage of this type is written by code that knows nothing of variants.
    pub(super) fn open_storage(&mut self, ty: &Type) {
        self.open.extend(self.held(ty, false));
    }

    /// `unproven_casts` is set if casts may stay unproven.
    pub(super) fn find_sources(
        &mut self,
        registry: &Table<String, TFuncRef>,
        functions: &[TFunction],
        tests: &[TFunction],
        unproven_casts: bool,
    ) {
        for callee in registry.values().filter(|f| f.is_extern) {
            self.open.extend(self.held(&callee.return_type, true));
            for ty in &callee.param_types {
                // C calls a function with whatever it likes.
                if matches!(ty, Type::Pointer(_) | Type::Slice(_) | Type::Fn { .. }) {
                    self.open.extend(self.held(ty, true));
                }
            }
        }

        // A container never hands out elements it has not stored before.
        let containers: HashSet<&str> = self
            .layouts
            .iter()
            .filter(|(_, layout)| layout.live_elems.is_some() || layout.map_drop.is_some())
            .filter_map(|(key, _)| key.split("::").next())
            .collect();
        for func in functions.iter().chain(tests) {
            let container = func.key.split("::").next().is_some_and(|m| containers.contains(m));
            let mut read = |contract: &TContract| each_expr(&contract.expr, &mut |e| self.open_cast(e));
            func.requires.iter().chain(&func.ensures).for_each(&mut read);
            each_stmt(&func.body, &mut |stmt: &TStmt| {
                if let TStmt::While { invariants, .. } | TStmt::For { invariants, .. } = stmt {
                    invariants.iter().for_each(&mut read);
                }
            });
            let mut checked: HashSet<*const TExpr> = HashSet::default();
            each_stmt(&func.body, &mut |stmt: &TStmt| {
                own_exprs(stmt, &mut |e| each_expr(e, &mut |e: &TExpr| match &e.kind {
                    TExprKind::MakeSlice { elem_ty, .. } | TExprKind::NewArray { elem_ty, .. }
                        if !container =>
                    {
                        self.open_zeroed(elem_ty);
                    }
                    TExprKind::Cast { from_ty: Type::Fn { params, .. }, to_ty, .. }
                        if !matches!(to_ty, Type::Fn { .. }) =>
                    {
                        params.iter().for_each(|ty| self.open.extend(self.held(ty, true)));
                    }
                    // `v[i].x` reads the element itself, after a check of `i`.
                    TExprKind::IndexLoad { base, index, .. } if is_checked(index) => {
                        checked.insert(std::ptr::from_ref::<TExpr>(base));
                    }
                    // `v.data[i]` may read memory that nobody has filled.
                    TExprKind::FieldLoad { base, field_ty: Type::Pointer(elem), .. }
                        if !container
                            && self.is_container(&base.ty)
                            && !checked.contains(&std::ptr::from_ref(e))
                            && !matches!(base.kind, TExprKind::LoadLocal(slot) if func.slot_names[slot] == "__qed_for_iter") =>
                    {
                        self.open.extend(self.held(elem, false));
                    }
                    TExprKind::Cast { .. } if unproven_casts => self.open_cast(e),
                    _ => {
                        if let Some(place) = e.taken_place().filter(|_| !container) {
                            self.open_zeroed(&place.ty);
                        }
                    }
                }));
            });
        }
    }

    /// Its memory has room for more than its elements.
    fn is_container(&self, ty: &Type) -> bool {
        let Type::Pointer(owner) = ty else { return false };
        let Type::Struct(Some(module), name) = &**owner else { return false };
        self.layouts.get(&format!("{module}::{name}")).is_some_and(|layout| layout.live_elems.is_some())
    }

    /// Nothing checks the number.
    fn open_cast(&mut self, e: &TExpr) {
        if let TExprKind::Cast { expr, from_ty: Type::Int, to_ty: Type::Enum(key, _) } = &e.kind {
            if !matches!(expr.kind, TExprKind::IntLit(_)) {
                self.open.extend(self.tags.get_key_value(key).map(|(key, _)| key.as_str()));
            }
        }
    }

    /// All bytes of a value of this type are zero.
    fn open_zeroed(&mut self, ty: &Type) {
        let zeroed = self.held(ty, false);
        self.open.extend(zeroed.into_iter().filter(|key| !self.tags[*key].contains(&0)));
    }

    /// The first and the last variant, if every value of the type is one.
    pub(super) fn range(&self, ty: &Type) -> Option<(i128, i128)> {
        let Type::Enum(key, _) = ty else { return None };
        let tags = self.tags.get(key).filter(|_| !self.is_open(ty))?;
        Some((i128::from(*tags.first()?), i128::from(*tags.last()?)))
    }

    /// Plain enums stored in a value of this type, or also behind its pointers.
    fn held(&self, ty: &Type, behind: bool) -> HashSet<&'a str> {
        let (mut found, mut seen) = (HashSet::default(), HashSet::default());
        let mut work = vec![ty.clone()];
        while let Some(ty) = work.pop() {
            let key = match ty {
                Type::Pointer(inner) | Type::Slice(inner) => {
                    work.extend(behind.then_some(*inner));
                    continue;
                }
                Type::Fn { params, ret } => {
                    if behind {
                        work.extend(params.into_iter().chain([*ret]));
                    }
                    continue;
                }
                Type::Enum(key, _) => key,
                Type::Struct(Some(module), name) => format!("{module}::{name}"),
                _ => continue,
            };
            match (self.tags.get_key_value(&key), self.layouts.get_key_value(&key)) {
                (Some((key, _)), _) => drop(found.insert(key.as_str())),
                (None, Some((key, layout))) if seen.insert(key) => {
                    work.extend(layout.fields.iter().map(|(_, ty, _)| ty.clone()));
                    work.extend(layout.enum_variants.iter().filter_map(|(_, payload)| payload.clone()));
                }
                _ => {}
            }
        }
        found
    }
}

/// The index went through the check of a container. The program may have
/// functions with these names too, but only the compiler sets `by_index`.
fn is_checked(index: &TExpr) -> bool {
    matches!(&index.kind, TExprKind::Call { callee_key, by_index: true, .. }
        if callee_key.ends_with("__check_index") || callee_key.ends_with("__position"))
}
