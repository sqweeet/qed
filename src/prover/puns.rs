//! Pointers that are used with two types. A write through one of them can
//! change the fields a pointer of the other type leads to.
use crate::sema::ir::{TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::effects::{Effects, World};
use super::walk::{each_expr, each_stmt, own_exprs};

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

    /// Finds explicit casts and the places where `*T` silently becomes `ptr`.
    pub(super) fn find_puns(&mut self, functions: &[TFunction], tests: &[TFunction]) {
        let mut pairs: Vec<(Type, Type)> = Vec::new();
        for func in functions.iter().chain(tests) {
            each_stmt(&func.body, &mut |stmt| {
                match stmt {
                    TStmt::StoreLocal { slot, value, .. } => {
                        pairs.push((value.ty.clone(), func.slot_types[*slot].clone()));
                    }
                    TStmt::StoreIndex { elem_ty: ty, value, .. }
                    | TStmt::StoreField { field_ty: ty, value, .. } => {
                        pairs.push((value.ty.clone(), ty.clone()));
                    }
                    TStmt::Return { value: Some(value), .. } => {
                        pairs.push((value.ty.clone(), func.return_type.clone()));
                    }
                    _ => {}
                }
                own_exprs(stmt, &mut |e| each_expr(e, &mut |e| match &e.kind {
                    TExprKind::Cast { from_ty, to_ty, .. } => {
                        pairs.push((from_ty.clone(), to_ty.clone()));
                    }
                    TExprKind::Call { callee_key, args, .. } => {
                        if let Some(callee) = self.registry.get(callee_key) {
                            let types = args.iter().map(|a| a.ty.clone());
                            pairs.extend(types.zip(callee.param_types.iter().cloned()));
                        }
                    }
                    TExprKind::CallIndirect { callee, args } => {
                        if let Type::Fn { params, .. } = &callee.ty {
                            pairs.extend(args.iter().map(|a| a.ty.clone()).zip(params.iter().cloned()));
                        }
                    }
                    TExprKind::NewStruct { field_inits, .. } => {
                        pairs.extend(field_inits.iter().map(|(_, ty, e)| (e.ty.clone(), ty.clone())));
                    }
                    _ => {}
                }));
            });
        }
        pairs.retain(|(from, to)| self.pun(from, to));
        self.find_foreign(functions, tests, &pairs);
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
