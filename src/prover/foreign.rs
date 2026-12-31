//! What C code can do with addresses. A typed pointer that C returns, passes to
//! a callback or writes into memory may lead into any object it has seen, so it
//! counts like a cast. C code is trusted in one thing: a `*T` leads to a whole
//! `T`, or to an array of them.
use crate::sema::border::Border;
use crate::sema::ir::{TExprKind, TFunction};
use crate::syntax::ast::Type;

use super::effects::World;
use super::hash::HashSet;
use super::walk::{each_expr, each_stmt, own_exprs};

#[derive(Default)]
struct Foreign {
    /// Memory of these types is known to C.
    seen: HashSet<Type>,
    /// C can hand out pointers to these types.
    made: HashSet<Type>,
}

impl World<'_> {
    pub(super) fn find_foreign<'f>(
        &mut self, functions: impl Iterator<Item = &'f TFunction>, casts: &[(Type, Type)], border: &Border,
    ) {
        let mut found = Foreign::default();
        for callee in self.registry.values().filter(|callee| callee.is_extern) {
            callee.param_types.iter().for_each(|ty| self.given(ty, &mut found));
            self.taken(&callee.return_type, &mut found);
        }
        // Under another type the pointer can get to C as well.
        for (from, _) in casts {
            if let Type::Pointer(inner) = from {
                found.seen.insert((**inner).clone());
            }
        }
        // C follows the pointers in an object that it gets as `ptr`.
        for ty in border.hidden() {
            self.mark_punned(ty);
            found.seen.insert(ty.clone());
        }
        // Also functions in an object that C knows only as bytes.
        for (ty, made) in border.functions() {
            self.given(ty, &mut found);
            if made {
                self.taken(ty, &mut found);
            }
        }
        for func in functions {
            each_stmt(&func.body, &mut |stmt| own_exprs(stmt, &mut |e| each_expr(e, &mut |e| match &e.kind {
                // Also the arguments that `...` stands for.
                TExprKind::Call { callee_key, args, .. } if self.registry.get(callee_key).is_none_or(|f| f.is_extern) => {
                    args.iter().for_each(|arg| self.given(&arg.ty, &mut found));
                }
                _ => {}
            })));
        }
        if found.made.is_empty() {
            return;
        }
        let mut all: Vec<Type> = found.seen.into_iter().chain(found.made).collect();
        all.dedup();
        // One type alone is only ever used as itself.
        if all.iter().any(|ty| *ty != all[0]) {
            all.iter().for_each(|ty| self.mark_punned(ty));
        }
    }

    /// C gets a value of this type.
    fn given(&self, ty: &Type, found: &mut Foreign) {
        match ty {
            Type::Pointer(inner) | Type::Slice(inner) => self.shared(inner, found),
            Type::Str => self.shared(&Type::U8, found),
            Type::Fn { params, ret, .. } => {
                params.iter().for_each(|ty| self.taken(ty, found));
                self.given(ret, found);
            }
            // A struct by value, or a payload.
            Type::Struct(..) | Type::Enum(..) => self.inside(ty).iter().for_each(|ty| self.given(ty, found)),
            _ => {}
        }
    }

    /// C produces a value of this type.
    fn taken(&self, ty: &Type, found: &mut Foreign) {
        match ty {
            Type::Pointer(inner) | Type::Slice(inner) => {
                found.made.insert((**inner).clone());
                self.shared(inner, found);
            }
            Type::Str => drop(found.made.insert(Type::U8)),
            // The cast that makes use of it marks the other type.
            Type::Ptr => drop(found.made.insert(Type::Void)),
            Type::Fn { params, ret, .. } => {
                params.iter().for_each(|ty| self.given(ty, found));
                self.taken(ret, found);
            }
            Type::Struct(..) | Type::Enum(..) => self.inside(ty).iter().for_each(|ty| self.taken(ty, found)),
            _ => {}
        }
    }

    /// C can read and write memory that holds this type.
    fn shared(&self, ty: &Type, found: &mut Foreign) {
        if !found.seen.insert(ty.clone()) {
            return;
        }
        match ty {
            Type::Struct(..) => self.inside(ty).iter().for_each(|ty| match ty {
                Type::Struct(..) => self.shared(ty, found),
                _ => self.exchanged(ty, found),
            }),
            _ => self.exchanged(ty, found),
        }
    }

    fn exchanged(&self, ty: &Type, found: &mut Foreign) {
        self.given(ty, found);
        self.taken(ty, found);
    }

    /// The types of the fields or payloads.
    fn inside(&self, ty: &Type) -> Vec<Type> {
        match (ty, self.struct_id(ty)) {
            (_, Some(id)) => self.structs[id].fields.iter().map(|field| field.1.clone()).collect(),
            (Type::Enum(key, _), _) => {
                self.layouts.get(key).iter().flat_map(|l| &l.enum_variants).flat_map(|v| v.1.clone()).collect()
            }
            _ => Vec::new(),
        }
    }
}
