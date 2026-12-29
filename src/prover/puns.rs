//! Pointers that are used with two types. A write through one of them can
//! change the fields a pointer of the other type leads to.
use std::collections::HashMap;

use crate::sema::ir::{TExpr, TExprKind, TFuncRef, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::effects::{Effects, World};
use super::walk::{each_expr, each_stmt, own_exprs};

impl World<'_> {
    fn pun(&mut self, from: &Type, to: &Type) {
        let bytes = |ty: &Type| matches!(ty, Type::Pointer(e) if **e == Type::U8);
        let text_view = (*from == Type::Str && bytes(to)) || (bytes(from) && *to == Type::Str);
        let pointer = |ty: &Type| matches!(ty, Type::Ptr | Type::Pointer(_) | Type::Str);
        if from == to || text_view || !pointer(from) || !pointer(to) {
            return;
        }
        for ty in [from, to] {
            if let Type::Pointer(elem) = ty {
                match self.struct_id(elem) {
                    Some(id) => self.structs[id].punned = true,
                    None => drop(self.punned_elems.insert((**elem).clone())),
                }
            }
        }
    }

    pub(super) fn find_puns(&mut self, functions: &[TFunction], tests: &[TFunction]) {
        let mut pairs: Vec<(Type, Type)> = Vec::new();
        conversions(functions.iter().chain(tests), self.registry, &mut |from, to| {
            pairs.push((from.clone(), to.clone()));
        });
        pairs.iter().for_each(|(from, to)| self.pun(from, to));
    }

    /// A write through a pointer that is also used with another type.
    pub(super) fn punned_store(&self, eff: &mut Effects) {
        eff.text = true;
        eff.links = true;
        for id in (0..self.structs.len()).filter(|&id| self.structs[id].punned) {
            self.all_fields(id, &mut eff.fields);
        }
    }
}

/// Calls `f` with the types before and after every explicit cast, and at every
/// place where `*T` may silently become `ptr`.
pub(crate) fn conversions<'a>(
    functions: impl Iterator<Item = &'a TFunction>, registry: &HashMap<String, TFuncRef>,
    f: &mut dyn FnMut(&Type, &Type),
) {
    for func in functions {
        each_stmt(&func.body, &mut |stmt| {
            match stmt {
                TStmt::StoreLocal { slot, value, .. } => f(&value.ty, &func.slot_types[*slot]),
                TStmt::StoreIndex { elem_ty: ty, value, .. } | TStmt::StoreField { field_ty: ty, value, .. } => {
                    f(&value.ty, ty);
                }
                TStmt::Return { value: Some(value), .. } => f(&value.ty, &func.return_type),
                _ => {}
            }
            let contracts = match stmt {
                TStmt::Return { runtime_ensures: c, .. }
                | TStmt::While { invariants: c, .. }
                | TStmt::For { invariants: c, .. } => c.as_slice(),
                _ => &[],
            };
            let mut visit = |e: &TExpr| each_expr(e, &mut |e| match &e.kind {
                TExprKind::Cast { from_ty, to_ty, .. } => f(from_ty, to_ty),
                TExprKind::Call { callee_key, args, .. } => {
                    if let Some(callee) = registry.get(callee_key) {
                        args.iter().zip(&callee.param_types).for_each(|(a, ty)| f(&a.ty, ty));
                    }
                }
                TExprKind::CallIndirect { callee, args } => {
                    if let Type::Fn { params, .. } = &callee.ty {
                        args.iter().zip(params).for_each(|(a, ty)| f(&a.ty, ty));
                    }
                }
                TExprKind::NewStruct { field_inits, .. } => {
                    field_inits.iter().for_each(|(_, ty, e)| f(&e.ty, ty));
                }
                TExprKind::ArrayLit { elem_ty, elems, .. } => elems.iter().for_each(|e| f(&e.ty, elem_ty)),
                _ => {}
            });
            contracts.iter().for_each(|c| visit(&c.expr));
            own_exprs(stmt, &mut |e| visit(e));
        });
    }
}
