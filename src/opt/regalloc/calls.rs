//! Distinguish a completely call-free function from a local whose entire
//! lifetime fits between calls in an otherwise non-leaf function.

use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::weight_stmts;

/// Partition at top-level calls, keeping each branch or loop indivisible.
/// An equal, non-zero weight means every use and definition is in this one
/// region. Parameters are already defined in the prologue and cannot qualify.
pub(super) fn region_locals(func: &TFunction, weights: &[u64]) -> Vec<bool> {
    let mut private = vec![false; weights.len()];
    let mut part = vec![0; weights.len()];
    // Bound the extra scans of the slot table even for very large functions.
    for region in func.body.split(|s| !local_stmt::<true>(s)).filter(|s| !s.is_empty()).take(32) {
        part.fill(0);
        weight_stmts(region, 0, &mut part);
        for (slot, &total) in weights.iter().enumerate() {
            if total > 0 && total != u64::MAX && part[slot] == total {
                private[slot] = true;
            }
        }
    }
    for &(_, slot, _) in &func.params {
        private[slot] = false;
    }
    if let Some(slot) = func.result_slot {
        private[slot] = false;
    }
    private
}

/// Returns true iff `func` performs ZERO calls (including allocations, print, free, strcmp, traps).
pub fn is_leaf_function(func: &TFunction) -> bool {
    stmts_are_leaf::<false>(&func.body)
}

fn stmts_are_leaf<const TRAPS: bool>(stmts: &[TStmt]) -> bool {
    for s in stmts {
        if !local_stmt::<TRAPS>(s) {
            return false;
        }
    }
    true
}

pub(crate) fn stmt_is_leaf(stmt: &TStmt) -> bool {
    local_stmt::<false>(stmt)
}

// A bounds failure calls the diagnostic path and exits. It does not clobber
// live registers along any successful path. Still require a frame for the
// call and retain ordinary leaf rules for expression scheduling.
fn local_stmt<const TRAPS: bool>(stmt: &TStmt) -> bool {
    match stmt {
        TStmt::StoreLocal { value, .. } => local_expr::<TRAPS>(value),
        TStmt::StoreIndex {
            base,
            index,
            is_slice,
            check_bounds,
            value,
            ..
        } => {
            if !TRAPS && *is_slice && *check_bounds {
                return false;
            }
            local_expr::<TRAPS>(base) && local_expr::<TRAPS>(index) && local_expr::<TRAPS>(value)
        }
        TStmt::StoreField { base, value, .. } => local_expr::<TRAPS>(base) && local_expr::<TRAPS>(value),
        TStmt::Expr(e) => local_expr::<TRAPS>(e),
        TStmt::Prove {
            cond, emit_runtime_check, ..
        } => !*emit_runtime_check || (TRAPS && local_expr::<TRAPS>(cond)),
        TStmt::Assert { .. } | TStmt::StateMachine { .. } => false,
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            local_expr::<TRAPS>(cond)
                && stmts_are_leaf::<TRAPS>(then_body)
                && else_body.as_deref().map_or(true, stmts_are_leaf::<TRAPS>)
        }
        TStmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            if invariants.iter().any(|inv| inv.runtime_check) {
                return false;
            }
            local_expr::<TRAPS>(cond) && stmts_are_leaf::<TRAPS>(body)
        }
        TStmt::For {
            init,
            cond,
            step,
            invariants,
            body,
            ..
        } => {
            if invariants.iter().any(|inv| inv.runtime_check) {
                return false;
            }
            init.as_deref().map_or(true, local_stmt::<TRAPS>)
                && cond.as_ref().map_or(true, local_expr::<TRAPS>)
                && step.as_deref().map_or(true, local_stmt::<TRAPS>)
                && stmts_are_leaf::<TRAPS>(body)
        }
        TStmt::Return {
            value,
            runtime_ensures,
            ..
        } => {
            if !runtime_ensures.is_empty() {
                return false;
            }
            value.as_ref().map_or(true, local_expr::<TRAPS>)
        }
        TStmt::Block(inner) => stmts_are_leaf::<TRAPS>(inner),
        TStmt::Break | TStmt::Continue => true,
        TStmt::Defer { .. }
        | TStmt::Arena { .. }
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. } => false,
    }
}

pub fn expr_is_leaf(expr: &TExpr) -> bool {
    local_expr::<false>(expr)
}

fn local_expr<const TRAPS: bool>(expr: &TExpr) -> bool {
    match &expr.kind {
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_)
        | TExprKind::FuncRef { .. } => true,
        TExprKind::Unary { expr: i, .. }
        | TExprKind::Cast { expr: i, .. }
        | TExprKind::FieldLoad { base: i, .. }
        | TExprKind::SliceLen { slice: i }
        | TExprKind::SlicePtr { slice: i } => local_expr::<TRAPS>(i),
        TExprKind::Binary {
            op,
            lhs,
            rhs,
            check_div_zero,
        } => {
            if !TRAPS && *check_div_zero && matches!(op, BinOp::Div | BinOp::Mod) {
                return false;
            }
            if lhs.ty == Type::Str && matches!(op, BinOp::Eq | BinOp::Neq) {
                return false;
            }
            local_expr::<TRAPS>(lhs) && local_expr::<TRAPS>(rhs)
        }
        TExprKind::IndexLoad {
            base,
            index,
            is_slice,
            check_bounds,
            ..
        } => {
            if !TRAPS && *is_slice && *check_bounds {
                return false;
            }
            local_expr::<TRAPS>(base) && local_expr::<TRAPS>(index)
        }
        TExprKind::EncryptedStr { .. }
        | TExprKind::Call { .. }
        | TExprKind::BuiltinPrint { .. }
        | TExprKind::BuiltinFree { .. }
        | TExprKind::StrLen { .. }
        | TExprKind::StrBuild { .. }
        | TExprKind::NewArray { .. }
        | TExprKind::MakeSlice { .. }
        | TExprKind::ArrayLit { .. }
        | TExprKind::NewStruct { .. }
        | TExprKind::CallIndirect { .. }
        | TExprKind::Move { .. } => false,
    }
}
