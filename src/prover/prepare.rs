//! Rewrites functions before they are verified, so that the program does what
//! the proofs are about.
use std::collections::HashMap as Table;

use crate::sema::ir::{StructLayout, TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::effects::{Effects, World};
use super::hash::HashSet;
use super::walk::{each_expr, each_stmt, each_stmt_mut, parts_mut};

/// A postcondition speaks about the arguments of the caller. The body can
/// assign its parameters, so what the postcondition reads of them is copied at
/// the entry. A void function gets an explicit exit at its end to check it.
pub(super) fn keep_entry_values(func: &mut TFunction, layouts: &Table<String, StructLayout>) {
    if func.ensures.is_empty() {
        return;
    }
    let mut assigned = HashSet::default();
    each_stmt(&func.body, &mut |stmt| {
        if let TStmt::StoreLocal { slot, .. } = stmt {
            assigned.insert(*slot);
        }
    });
    let mut copies = Copies { func, layouts, assigned, whole: Table::new(), made: Vec::new() };
    let mut ensures = std::mem::take(&mut copies.func.ensures);
    ensures.iter_mut().for_each(|ens| copies.replace(&mut ens.expr));
    let made = copies.made;
    func.ensures = ensures;
    func.body.splice(0..0, made);
    if func.return_type == Type::Void && !matches!(func.body.last(), Some(TStmt::Return { .. })) {
        let exit = TStmt::Return { value: None, span: func.span, runtime_ensures: Vec::new() };
        func.body.push(exit);
    }
}

struct Copies<'a> {
    func: &'a mut TFunction,
    layouts: &'a Table<String, StructLayout>,
    assigned: HashSet<usize>,
    /// The copies of structs and enums, by parameter.
    whole: Table<usize, usize>,
    made: Vec<TStmt>,
}

impl Copies<'_> {
    fn replace(&mut self, expr: &mut TExpr) {
        let mut whole = None;
        let stale = match &expr.kind {
            // Methods and stores to fields change a struct or an enum in place.
            // The copy only borrows what the value owns: the memory check
            // refuses a postcondition that needs a part the body has freed.
            TExprKind::LoadLocal(slot) => {
                let in_place = expr.ty.is_value_aggregate(self.layouts);
                whole = in_place.then_some(*slot);
                (in_place || self.assigned.contains(slot)) && self.func.params.iter().any(|(_, param, _)| param == slot)
            }
            TExprKind::FieldLoad { .. } => self.in_param(expr) && self.can_copy(expr),
            TExprKind::SliceLen { slice } => self.in_param(slice),
            // A number, also after the body has released the text. Null has the length 0.
            TExprKind::StrLen { expr: text } => self.in_param(text) || self.is_param(text),
            _ => false,
        };
        if !stale {
            return parts_mut(expr, &mut |e| self.replace(e));
        }
        if let Some(copy) = whole.and_then(|param| self.whole.get(&param)) {
            expr.kind = TExprKind::LoadLocal(*copy);
            return;
        }
        let slot = self.func.slot_types.len();
        if let Some(param) = whole {
            self.whole.insert(param, slot);
        }
        self.func.slot_types.push(expr.ty.clone());
        self.func.slot_names.push(match &expr.kind {
            TExprKind::LoadLocal(param) => self.func.slot_names[*param].clone(),
            _ => "__qed_entry".into(),
        });
        let kind = TExprKind::LoadLocal(slot);
        let value = std::mem::replace(expr, TExpr { kind, ..expr.clone() });
        self.made.push(TStmt::StoreLocal { slot, value, span: self.func.span });
    }

    fn is_param(&self, expr: &TExpr) -> bool {
        matches!(&expr.kind, TExprKind::LoadLocal(slot) if self.func.params.iter().any(|(_, param, _)| param == slot))
    }

    /// The expression reads the storage of a struct passed by value.
    fn in_param(&self, expr: &TExpr) -> bool {
        match &expr.kind {
            TExprKind::LoadLocal(_) => expr.ty.is_value_struct() && self.is_param(expr),
            TExprKind::FieldLoad { base, .. } => base.ty.is_value_struct() && self.in_param(base),
            _ => false,
        }
    }

    /// Copying an owning field would make a second owner.
    fn can_copy(&self, expr: &TExpr) -> bool {
        let mut root = expr;
        while let TExprKind::FieldLoad { base, .. } = &root.kind {
            root = base;
        }
        let plain = match &root.ty {
            Type::Struct(Some(m), name) => {
                self.layouts.get(&format!("{m}::{name}")).is_some_and(|l| l.is_copyable)
            }
            _ => false,
        };
        let scalar = expr.ty.is_numeric() || expr.ty == Type::Bool;
        !expr.ty.is_value_aggregate(self.layouts) && (plain || scalar)
    }
}

/// Some stores of the assembly backends load the pointers and slices on the way
/// to an assigned place first, then run the index and the value. If one of these can replace such a
/// pointer, the store would use freed memory and the length of another slice.
/// Temporaries move the loads behind them. The calls keep their order.
pub(super) fn order_stores(func: &mut TFunction, world: &World) {
    let mut temps = Temps { types: &mut func.slot_types, names: &mut func.slot_names, made: Vec::new() };
    each_stmt_mut(&mut func.body, &mut |stmt| {
        let (base, index, value) = match stmt {
            TStmt::StoreIndex { base, index, value, .. } => (base, Some(index), value),
            TStmt::StoreField { base, value, .. } => (base, None, value),
            _ => return,
        };
        let mut later = Later::default();
        index.iter().map(|e| &**e).chain([&*value]).for_each(|e| later.add(world, e));
        if !later.may_replace(world, base) {
            return;
        }
        temps.settle(base);
        index.into_iter().for_each(|index| temps.hoist(index));
        temps.hoist(value);
        let mut block = std::mem::take(&mut temps.made);
        block.push(std::mem::replace(stmt, TStmt::Break));
        *stmt = TStmt::Block(block);
    });
}

/// The index of a load or a later argument can replace a slice in the same way.
/// Its address was taken before, so nothing is known about the length it has now.
pub(super) fn is_replaced(world: &World, slice: &TExpr, by: &[TExpr]) -> bool {
    let mut later = Later::default();
    by.iter().for_each(|expr| later.add(world, expr));
    later.may_replace(world, slice)
}

/// What runs between the loads of a place and the store.
#[derive(Default)]
struct Later {
    effects: Effects,
    calls: bool,
}

impl Later {
    fn add(&mut self, world: &World, expr: &TExpr) {
        world.expr_effects(expr, &mut self.effects);
        each_expr(expr, &mut |e| {
            self.calls |= matches!(e.kind, TExprKind::Call { .. } | TExprKind::CallIndirect { .. });
        });
    }

    fn may_replace(&self, world: &World, place: &TExpr) -> bool {
        match &place.kind {
            TExprKind::FieldLoad { base, offset, .. } => {
                let owner = if let Type::Pointer(inner) = &base.ty { inner } else { &base.ty };
                let field = world.struct_id(owner).and_then(|id| world.field_index(id, *offset));
                field.is_none_or(|field| self.effects.fields.contains(field)) && self.calls
                    || self.may_replace(world, base)
            }
            // An inline element is only an address. Otherwise it is a pointer or
            // slice.
            TExprKind::IndexLoad { base, elem_ty, .. } => {
                self.effects.links && !elem_ty.is_value_aggregate(world.layouts)
                    || self.may_replace(world, base)
            }
            TExprKind::SlicePtr { slice: inner } | TExprKind::Cast { expr: inner, .. } => {
                self.may_replace(world, inner)
            }
            _ => false,
        }
    }
}

struct Temps<'a> {
    types: &'a mut Vec<Type>,
    names: &'a mut Vec<String>,
    made: Vec<TStmt>,
}

impl Temps<'_> {
    /// Leaves only loads in a place.
    fn settle(&mut self, place: &mut TExpr) {
        match &mut place.kind {
            TExprKind::FieldLoad { base: inner, .. }
            | TExprKind::SlicePtr { slice: inner }
            | TExprKind::Cast { expr: inner, .. } => self.settle(inner),
            TExprKind::IndexLoad { base, index, .. } => {
                self.settle(base);
                self.hoist(index);
            }
            _ => self.hoist(place),
        }
    }

    fn hoist(&mut self, expr: &mut TExpr) {
        if matches!(expr.kind, TExprKind::LoadLocal(_) | TExprKind::IntLit(_)) {
            return;
        }
        let slot = self.types.len();
        self.types.push(expr.ty.clone());
        self.names.push("__qed_temp".into());
        let span = expr.span;
        let load = TExpr { kind: TExprKind::LoadLocal(slot), ty: expr.ty.clone(), span };
        let value = std::mem::replace(expr, load);
        self.made.push(TStmt::StoreLocal { slot, value, span });
    }
}
