//! Which enums can hold a number that is none of their variants. A cast from
//! `int` has to prove its value. Zeroed storage, C code and pointers with two
//! types can put any number into a variable, and nothing proves these.
use std::collections::HashMap as Table;

use crate::sema::ir::{StructLayout, TExpr, TExprKind, TFuncRef, TFunction, TStmt};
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
                if matches!(ty, Type::Pointer(_) | Type::Slice(_)) {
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
            each_stmt(&func.body, &mut |stmt: &TStmt| {
                own_exprs(stmt, &mut |e| each_expr(e, &mut |e: &TExpr| match &e.kind {
                    TExprKind::MakeSlice { elem_ty, .. } | TExprKind::NewArray { elem_ty, .. }
                        if !container =>
                    {
                        let zero_is_missing = |key: &&str| !self.tags[*key].contains(&0);
                        let zeroed = self.held(elem_ty, false);
                        self.open.extend(zeroed.into_iter().filter(zero_is_missing));
                    }
                    TExprKind::Cast { expr, from_ty: Type::Int, to_ty: Type::Enum(key, _) }
                        if unproven_casts && !matches!(expr.kind, TExprKind::IntLit(_)) =>
                    {
                        self.open.extend(self.tags.get_key_value(key).map(|(key, _)| key.as_str()));
                    }
                    _ => {}
                }));
            });
        }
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
