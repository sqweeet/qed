//! Number fields that are never negative, like `len` of a `Vec`. Nobody states
//! this, so it has to be proven: every write to the field in the whole program
//! stores a number that is not negative, given that the fields are not negative
//! so far. New memory is zero. A struct that C code or a pointer of another
//! type can reach has no such fields, and neither has one that this program
//! never creates: nothing would be known about a library read on its own.
use std::cell::RefCell;

use crate::sema::ir::{Static, StaticValue, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::effects::{FieldSet, StructId, World};
use super::solver::Solver;
use super::symbolic::{negative_writes, Summaries};
use super::walk::{each_expr, each_stmt, own_exprs};

/// Each round drops the fields that a write breaks. Real programs need two.
const ROUNDS: usize = 8;

/// The fields known so far. Empty until a proof needs them.
#[derive(Default)]
pub(super) struct Natural(RefCell<FieldSet>);

impl World<'_> {
    pub(super) fn is_natural(&self, id: StructId, offset: usize) -> bool {
        self.field_index(id, offset).is_some_and(|field| self.natural.0.borrow().contains(field))
    }

    /// Finds the fields. False if there are none.
    pub(super) fn find_natural(
        &self,
        functions: &[&TFunction],
        statics: &[Static],
        summaries: &Summaries,
        solver: &mut Solver,
    ) -> bool {
        let mut fields = self.written_here(functions, statics);
        let writers: Vec<&TFunction> = functions.iter().copied().filter(|func| self.writes_any(func, &fields)).collect();
        for _ in 0..ROUNDS {
            if fields.is_empty() {
                break;
            }
            *self.natural.0.borrow_mut() = fields.clone();
            let before = fields.clone();
            for func in &writers {
                match negative_writes(func, self, summaries, solver) {
                    Some(broken) => broken.into_iter().for_each(|field| fields.remove(field)),
                    // Not followed to the end: any of its writes may be wrong.
                    None => self.each_write(func, &mut |field| fields.remove(field)),
                }
            }
            if fields == before {
                return true;
            }
        }
        // The last set tried is not proven, so none of it may stay.
        *self.natural.0.borrow_mut() = FieldSet::default();
        false
    }

    /// The `int` fields that only statements of the program write.
    fn written_here(&self, functions: &[&TFunction], statics: &[Static]) -> FieldSet {
        let mut foreign: Vec<Type> = self.punned_elems.iter().cloned().collect();
        for callee in self.registry.values().filter(|callee| callee.is_extern) {
            foreign.extend(callee.param_types.iter().chain([&callee.return_type]).flat_map(parts));
        }
        let mut negative = Vec::new();
        let mut created = vec![false; self.structs.len()];
        for func in functions {
            each_stmt(&func.body, &mut |stmt| own_exprs(stmt, &mut |e| each_expr(e, &mut |e| match &e.kind {
                // Also the arguments that `...` stands for.
                TExprKind::Call { callee_key, args, .. } if self.registry.get(callee_key).is_none_or(|f| f.is_extern) => {
                    foreign.extend(args.iter().flat_map(|arg| parts(&arg.ty)));
                }
                TExprKind::NewStruct { .. } => {
                    let object = if let Type::Pointer(inner) = &e.ty { inner } else { &e.ty };
                    self.struct_id(object).into_iter().for_each(|id| created[id] = true);
                }
                // The first values of module variables are data.
                TExprKind::FuncRef { target_sym } => {
                    let Type::Pointer(object) = &e.ty else { return };
                    let (Some(id), Some(data)) = (self.struct_id(object), statics.iter().find(|s| s.sym == *target_sym)) else {
                        return;
                    };
                    created[id] = true;
                    let first = data.values.iter().enumerate();
                    let below = first.filter(|(_, value)| !matches!(value, StaticValue::Word(0..)));
                    // A number here that is not at the start of a field would
                    // be hard to place, so it counts for the whole struct.
                    let all = || self.structs[id].fields.iter().filter_map(|f| self.field_index(id, f.2)).collect();
                    let place = |i: usize| self.field_index(id, i * 8).map_or_else(all, |field| vec![field]);
                    negative.extend(below.flat_map(|(i, _)| place(i)));
                }
                _ => {}
            })));
        }
        let mut reached: Vec<bool> = self.structs.iter().map(|info| info.punned).collect();
        let punned = (0..self.structs.len()).filter(|&id| self.structs[id].punned);
        let behind = punned.flat_map(|id| self.structs[id].fields.iter().map(|f| f.1.clone()));
        for ty in behind.chain(foreign) {
            self.reachable(&ty).into_iter().for_each(|id| reached[id] = true);
        }

        let mut fields = FieldSet::default();
        for id in (0..self.structs.len()).filter(|&id| created[id] && !reached[id]) {
            for (_, _, offset) in self.structs[id].fields.iter().filter(|f| f.1 == Type::Int) {
                self.field_index(id, *offset).into_iter().for_each(|field| fields.insert(field));
            }
        }
        negative.into_iter().for_each(|field| fields.remove(field));
        fields
    }

    fn writes_any(&self, func: &TFunction, fields: &FieldSet) -> bool {
        let mut found = false;
        self.each_write(func, &mut |field| found |= fields.contains(field));
        found
    }

    /// The fields that statements of the function store a value to.
    fn each_write(&self, func: &TFunction, visit: &mut impl FnMut(usize)) {
        each_stmt(&func.body, &mut |stmt| {
            if let TStmt::StoreField { base, offset, .. } = stmt {
                self.owned_field(&base.ty, *offset).into_iter().for_each(&mut *visit);
            }
            own_exprs(stmt, &mut |e| each_expr(e, &mut |e| {
                if let TExprKind::NewStruct { field_inits, .. } = &e.kind {
                    let fields = field_inits.iter().filter_map(|(offset, ..)| self.owned_field(&e.ty, *offset));
                    fields.for_each(&mut *visit);
                }
            }));
        });
    }

    /// The number of a field of a struct, or of the struct a pointer leads to.
    pub(super) fn owned_field(&self, owner: &Type, offset: usize) -> Option<usize> {
        let object = if let Type::Pointer(inner) = owner { inner } else { owner };
        self.field_index(self.struct_id(object)?, offset)
    }

    pub(super) fn is_natural_field(&self, field: usize) -> bool {
        self.natural.0.borrow().contains(field)
    }
}

/// The type itself, or what a callback takes and returns.
fn parts(ty: &Type) -> Vec<Type> {
    match ty {
        Type::Fn { params, ret, .. } => params.iter().chain([&**ret]).flat_map(parts).collect(),
        Type::Pointer(inner) | Type::Slice(inner) => {
            let mut all = parts(inner);
            all.push(ty.clone());
            all
        }
        _ => vec![ty.clone()],
    }
}
