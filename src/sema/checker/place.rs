//! Evaluation order of assignments.
//!
//! The indices of the target run first, from left to right, then the value,
//! then the path to the object, with any call that finds it. Only then are the
//! bounds checked and the element written, so a value that replaces the buffer
//! (`b.data[i] = b.grow()`) stores into the new one. Each part runs once, also
//! in `get(x).n += 1`. Expressing this in the IR keeps the prover, the memory
//! pass and every backend on the same order.
use crate::sema::effects::has_effects;
use crate::sema::ir::*;
use crate::sema::visit::expr_mut;
use crate::syntax::ast::{AssignOp, Type};

use super::index::{is_address, is_check, is_lookup, unchecked_index};
use super::FnChecker;

impl FnChecker<'_> {
    /// Moves the indices inside a target path to `setup` when they have
    /// effects, or when code that runs later could change what they read.
    pub(super) fn settle_indices(&mut self, mut place: TExpr, later: bool, setup: &mut Vec<TStmt>) -> TExpr {
        let is_element = self.is_element(&place);
        let is_address = is_address(&place);
        match &mut place.kind {
            TExprKind::FieldLoad { base, .. }
            | TExprKind::SlicePtr { slice: base }
            | TExprKind::Cast { expr: base, .. } => {
                **base = self.settle_indices(take(base), later, setup);
            }
            TExprKind::IndexLoad { base, index, .. } => {
                // A vector checks its bounds when the element is reached.
                let at = unchecked_index(index);
                let index_runs = has_effects(at);
                **base = self.settle_indices(take(base), later || index_runs, setup);
                *at = self.settle_index(take(at), later, setup);
                check_same(index, base);
            }
            TExprKind::Call { args, .. } if is_element => {
                let index_runs = has_effects(&args[1]);
                args[0] = self.settle_indices(take(&mut args[0]), later || index_runs, setup);
                args[1] = self.settle_index(take(&mut args[1]), later, setup);
            }
            TExprKind::Call { args, .. } if is_address => {
                args[0] = self.settle_indices(take(&mut args[0]), later, setup);
            }
            _ => {}
        }
        place
    }

    /// `op=` names its target twice. A target found through a call is looked
    /// up once, after the right side.
    pub(super) fn settle_compound(
        &mut self,
        place: TExpr,
        op: AssignOp,
        rhs: TExpr,
        setup: &mut Vec<TStmt>,
    ) -> (TExpr, TExpr) {
        if op == AssignOp::Assign || !has_effects(&place) {
            return (place, rhs);
        }
        let rhs = if reads_only_locals(&rhs) { rhs } else { self.save(rhs, setup) };
        (self.save_calls(place, setup), rhs)
    }

    fn save_calls(&mut self, mut place: TExpr, setup: &mut Vec<TStmt>) -> TExpr {
        let runs = has_effects(&place);
        if let TExprKind::IndexLoad { base, index, .. } = &mut place.kind {
            **base = self.save_calls(take(base), setup);
            check_same(index, base);
            if is_lookup(index) {
                **index = self.save(take(index), setup);
            }
            return place;
        }
        match &mut place.kind {
            TExprKind::FieldLoad { base, .. }
            | TExprKind::SlicePtr { slice: base }
            | TExprKind::Cast { expr: base, .. } => {
                **base = self.save_calls(take(base), setup);
                place
            }
            _ if runs => self.save(place, setup),
            _ => place,
        }
    }

    pub(super) fn settle_index(&mut self, index: TExpr, later: bool, setup: &mut Vec<TStmt>) -> TExpr {
        if has_effects(&index) || later && !reads_only_locals(&index) {
            self.save(index, setup)
        } else {
            index
        }
    }

    /// Runs the value before the target path is read.
    pub(super) fn settle_value(&mut self, mut value: TExpr, place: &TExpr, ty: &Type, setup: &mut Vec<TStmt>) -> TExpr {
        let runs = has_effects(&value);
        let watched = has_effects(place) && !reads_only_locals(&value) && !is_apart(&value, place);
        if !(runs && !self.has_fixed_address(place) || watched) {
            return value;
        }
        value.ty = ty.clone();
        self.save(value, setup)
    }

    /// True if no memory is read to find the object: a local, or a value
    /// struct nested in one.
    fn has_fixed_address(&self, place: &TExpr) -> bool {
        match &place.kind {
            TExprKind::LoadLocal(_) => true,
            TExprKind::FieldLoad { base, field_ty, .. } => {
                field_ty.is_value_aggregate(self.struct_layouts) && self.has_fixed_address(base)
            }
            _ => false,
        }
    }

    fn save(&mut self, value: TExpr, setup: &mut Vec<TStmt>) -> TExpr {
        let (ty, span) = (value.ty.clone(), value.span);
        let slot = self.alloc_anon_slot("__qed_assign", ty.clone());
        setup.push(TStmt::StoreLocal { slot, value, span });
        TExpr { kind: TExprKind::LoadLocal(slot), ty, span }
    }
}

/// The check of an index looks at the container that `base` is the buffer of.
fn check_same(index: &mut TExpr, base: &TExpr) {
    if !is_check(index) {
        return;
    }
    if let (TExprKind::Call { args, .. }, TExprKind::FieldLoad { base: container, .. }) = (&mut index.kind, &base.kind) {
        args[0] = TExpr::clone(container);
    }
}

pub(super) fn after_setup(mut setup: Vec<TStmt>, store: TStmt) -> TStmt {
    if setup.is_empty() {
        return store;
    }
    setup.push(store);
    TStmt::Block(setup)
}

fn take(e: &mut TExpr) -> TExpr {
    let empty = TExpr { kind: TExprKind::NullLit, ty: Type::Null, span: e.span };
    std::mem::replace(e, empty)
}

/// A struct or enum variable that the target does not mention: finding the
/// target cannot change it, and without a copy it can still be given away.
fn is_apart(value: &TExpr, place: &TExpr) -> bool {
    let TExprKind::LoadLocal(slot) = value.kind else { return false };
    let mut used = false;
    expr_mut(&mut place.clone(), &mut |e| {
        used |= matches!(e.kind, TExprKind::LoadLocal(at) | TExprKind::Move { slot: at } if at == slot);
    });
    !used
}

/// True if no call can change the result. A method reaches an inline struct
/// through its address, so a local that holds one does not count.
fn reads_only_locals(e: &TExpr) -> bool {
    match &e.kind {
        TExprKind::IntLit(_) | TExprKind::BoolLit(_) | TExprKind::FloatLit(_) => true,
        TExprKind::LoadLocal(_) => !matches!(e.ty, Type::Struct(..) | Type::Enum(..)),
        TExprKind::Unary { expr, .. } | TExprKind::Cast { expr, .. } => reads_only_locals(expr),
        TExprKind::Binary { lhs, rhs, .. } => reads_only_locals(lhs) && reads_only_locals(rhs),
        _ => false,
    }
}
