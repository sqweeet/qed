//! Which variables may stay where they are while later operands run?
//!
//! In `join(list, load()?)` the statements of `load()?` run between the two
//! operands. A copy of `list` would only borrow from it, and could not be given
//! to an `own` parameter. No copy is needed if these statements leave it alone.
use crate::sema::ir::*;
use crate::sema::visit::{expr_mut, exprs_mut, stores_into};
use crate::syntax::ast::Type;

use super::FnChecker;

impl FnChecker<'_> {
    /// Is `e` a variable with an owner that `later` does not change?
    pub(super) fn stays(&self, e: &TExpr, later: &mut [Vec<TStmt>]) -> bool {
        let TExprKind::LoadLocal(slot) = e.kind else { return false };
        if e.ty != Type::Str && !self.has_one_owner(&e.ty) {
            return false;
        }
        let is_struct = e.ty.is_value_struct();
        !later.iter_mut().any(|stmts| stores_into(stmts, slot) || is_struct && changes_struct(stmts, slot))
    }
}

/// A struct by value also changes through its fields, and through its address
/// in a call. Only reading a field of it is harmless.
fn changes_struct(stmts: &mut [TStmt], slot: usize) -> bool {
    let (mut uses, mut reads) = (0, 0);
    exprs_mut(stmts, &mut |e| {
        uses += usize::from(matches!(e.kind, TExprKind::LoadLocal(from) if from == slot));
        let TExprKind::FieldLoad { base, .. } = &e.kind else { return };
        let is_part = e.ty.is_value_struct();
        reads += usize::from(!is_part && matches!(base.kind, TExprKind::LoadLocal(from) if from == slot));
    });
    uses != reads || stores_part(stmts, slot)
}

fn stores_part(stmts: &mut [TStmt], slot: usize) -> bool {
    let leads_there = |base: &mut TExpr| {
        let mut found = false;
        expr_mut(base, &mut |e| found |= matches!(e.kind, TExprKind::LoadLocal(from) if from == slot));
        found
    };
    stmts.iter_mut().any(|stmt| match stmt {
        TStmt::StoreField { base, .. } | TStmt::StoreIndex { base, .. } => leads_there(base),
        TStmt::Block(body) | TStmt::Arena { body, .. } | TStmt::While { body, .. } => stores_part(body, slot),
        TStmt::For { init, step, body, .. } => {
            let mut ends = init.iter_mut().chain(step);
            stores_part(body, slot) || ends.any(|stmt| stores_part(std::slice::from_mut(stmt), slot))
        }
        TStmt::If { then_body, else_body, .. } => {
            stores_part(then_body, slot) || else_body.as_deref_mut().is_some_and(|body| stores_part(body, slot))
        }
        TStmt::Defer { stmt, .. } => stores_part(std::slice::from_mut(stmt), slot),
        _ => false,
    })
}
