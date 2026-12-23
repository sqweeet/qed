//! A successful check of slice[i] dominates later accesses to the same
//! header and index in a straight-line block. Remember the check only,
//! never the value of an element (other slices may alias the buffer).
use std::collections::HashSet;

use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

type Checked = HashSet<(usize, usize)>;

pub(super) fn reuse_checks(stmts: &mut [TStmt]) {
    let mut known = Checked::new();
    for stmt in stmts {
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                if !independent(value) {
                    known.clear();
                    continue;
                }
                visit(value, &known);
                if let TExprKind::IndexLoad { base, index, is_slice: true, check_bounds: true, .. } = &value.kind {
                    if let Some(key) = access(base, index) { known.insert(key); }
                }
                known.retain(|&(base, index)| base != *slot && index != *slot);
            }
            TStmt::StoreIndex { base, index, is_slice: true, check_bounds, value, elem_ty, .. }
                if matches!(elem_ty, Type::Int | Type::U8 | Type::Bool | Type::Float) =>
            {
                // Preserve the order of the store's own check and evaluation
                // of its value. Only use facts from *previous* statements.
                if let Some(key) = access(base, index) {
                    if independent(value) {
                        if known.contains(&key) {
                            *check_bounds = false;
                        }
                        visit(value, &known);
                        if *check_bounds { known.insert(key); }
                        continue;
                    }
                }
                known.clear();
            }
            TStmt::Return { value: Some(value), .. } if independent(value) => {
                visit(value, &known);
                known.clear();
            }
            TStmt::If { then_body, else_body, .. } => {
                reuse_checks(then_body);
                if let Some(other) = else_body { reuse_checks(other); }
                known.clear();
            }
            TStmt::While { body, .. } | TStmt::For { body, .. }
            | TStmt::Arena { body, .. } | TStmt::Block(body) => {
                reuse_checks(body);
                known.clear();
            }
            _ => known.clear(),
        }
    }
}

fn access(base: &TExpr, index: &TExpr) -> Option<(usize, usize)> {
    match (&base.kind, &index.kind) {
        (TExprKind::LoadLocal(a), TExprKind::LoadLocal(i))
            if matches!(base.ty, Type::Slice(_)) && index.ty == Type::Int => Some((*a, *i)),
        _ => None,
    }
}

fn independent(value: &TExpr) -> bool {
    match &value.kind {
        TExprKind::LoadLocal(_) | TExprKind::IntLit(_) |
        TExprKind::FloatLit(_) | TExprKind::BoolLit(_) => true,
        TExprKind::Unary { expr, .. } | TExprKind::Cast { expr, .. } => independent(expr),
        TExprKind::Binary { op, lhs, rhs, .. } if !matches!(op, BinOp::And | BinOp::Or) =>
            independent(lhs) && independent(rhs),
        TExprKind::IndexLoad { base, index, is_slice: true, .. } => access(base, index).is_some(),
        _ => false,
    }
}

// Consult only facts from earlier statements. Backends may schedule the
// operands within a single expression differently.
fn visit(e: &mut TExpr, known: &Checked) {
    if known.is_empty() { return; }
    match &mut e.kind {
        TExprKind::Unary { expr, .. } | TExprKind::Cast { expr, .. } => visit(expr, known),
        TExprKind::Binary { lhs, rhs, .. } => {
            visit(lhs, known);
            visit(rhs, known);
        }
        TExprKind::IndexLoad { base, index, is_slice: true, check_bounds, .. } => {
            if access(base, index).is_some_and(|key| known.contains(&key)) {
                *check_bounds = false;
            }
        }
        _ => {}
    }
}
