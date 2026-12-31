//! Pointers that are used with two types. A write through one of them can
//! change the fields a pointer of the other type leads to.
use std::collections::HashMap;

use crate::sema::border::Border;
use crate::sema::ir::{TExpr, TExprKind, TFuncRef, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::effects::{Effects, World};
use super::walk::{contracts, each_expr, each_stmt, own_exprs};

impl World<'_> {
    /// True if a pointer changes its type.
    fn pun(&mut self, from: &Type, to: &Type) -> bool {
        let bytes = |ty: &Type| matches!(ty, Type::Pointer(e) if **e == Type::U8);
        let text_view = (*from == Type::Str && bytes(to)) || (bytes(from) && *to == Type::Str);
        let pointer = |ty: &Type| matches!(ty, Type::Ptr | Type::Pointer(_) | Type::Str);
        if from == to || text_view || !pointer(from) || !pointer(to) {
            return false;
        }
        for ty in [from, to] {
            if let Type::Pointer(elem) = ty {
                self.mark_punned(elem);
            }
        }
        true
    }

    pub(super) fn mark_punned(&mut self, elem: &Type) {
        match self.struct_id(elem) {
            Some(id) => self.structs[id].punned = true,
            None => drop(self.punned_elems.insert(elem.clone())),
        }
    }

    /// A struct inside of a punned one lies in the same memory, and so does the
    /// one around it.
    fn spread_puns(&mut self) {
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        for (id, info) in self.structs.iter().enumerate() {
            pairs.extend(info.fields.iter().filter_map(|f| Some((id, self.struct_id(&f.1)?))));
        }
        loop {
            let half: Vec<_> = pairs.iter().filter(|(a, b)| self.structs[*a].punned != self.structs[*b].punned).collect();
            if half.is_empty() {
                return;
            }
            for (a, b) in half {
                self.structs[*a].punned = true;
                self.structs[*b].punned = true;
            }
        }
    }

    pub(super) fn find_puns(&mut self, functions: &[TFunction], tests: &[TFunction], border: &Border) {
        let mut pairs: Vec<(Type, Type)> = Vec::new();
        conversions(functions.iter().chain(tests), self.registry, &mut |from, to, _| {
            pairs.push((from.clone(), to.clone()));
        });
        pairs.retain(|(from, to)| self.pun(from, to));
        self.find_foreign(functions, tests, &pairs, border);
        self.spread_puns();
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
/// place where `*T` may silently become `ptr`. The expression is the cast, or the
/// value there.
pub(crate) fn conversions<'a>(
    functions: impl Iterator<Item = &'a TFunction>, registry: &HashMap<String, TFuncRef>,
    f: &mut dyn FnMut(&Type, &Type, &TExpr),
) {
    for func in functions {
        let visit = |f: &mut dyn FnMut(&Type, &Type, &TExpr), e: &TExpr| each_expr(e, &mut |e| match &e.kind {
            TExprKind::Cast { from_ty, to_ty, .. } => f(from_ty, to_ty, e),
            TExprKind::Call { callee_key, args, .. } => {
                if let Some(callee) = registry.get(callee_key) {
                    args.iter().zip(&callee.param_types).for_each(|(a, ty)| f(&a.ty, ty, a));
                }
            }
            TExprKind::CallIndirect { callee, args } => {
                if let Type::Fn { params, .. } = &callee.ty {
                    args.iter().zip(params).for_each(|(a, ty)| f(&a.ty, ty, a));
                }
            }
            TExprKind::NewStruct { field_inits, .. } => {
                field_inits.iter().for_each(|(_, ty, e)| f(&e.ty, ty, e));
            }
            TExprKind::ArrayLit { elem_ty, elems, .. } => elems.iter().for_each(|e| f(&e.ty, elem_ty, e)),
            _ => {}
        });
        func.requires.iter().chain(&func.ensures).for_each(|c| visit(f, &c.expr));
        each_stmt(&func.body, &mut |stmt| {
            match stmt {
                TStmt::StoreLocal { slot, value, .. } => f(&value.ty, &func.slot_types[*slot], value),
                TStmt::StoreIndex { elem_ty: ty, value, .. } | TStmt::StoreField { field_ty: ty, value, .. } => {
                    f(&value.ty, ty, value);
                }
                TStmt::Return { value: Some(value), .. } => f(&value.ty, &func.return_type, value),
                _ => {}
            }
            contracts(stmt).iter().for_each(|c| visit(f, &c.expr));
            own_exprs(stmt, &mut |e| visit(f, e));
        });
    }
}
