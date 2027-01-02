//! Jump threading for a scalar decision tree followed by a lowered match.
//! Every path computes a constant tag. Route that path straight to its arm,
//! leaving ordinary dead-store elimination to decide if the tag is still live.

use crate::sema::ir::{TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

const MAX_ARMS: usize = 16;

fn tag_test(stmt: &TStmt) -> Option<(usize, i64)> {
    let TStmt::If { cond, .. } = stmt else { return None };
    let TExprKind::Binary { op: BinOp::Eq, lhs, rhs, .. } = &cond.kind else {
        return None;
    };
    match (&lhs.kind, &rhs.kind, &lhs.ty) {
        (TExprKind::LoadLocal(slot), TExprKind::IntLit(tag), Type::Int | Type::U8 | Type::Narrow(_) | Type::Enum(..)) => {
            Some((*slot, *tag))
        }
        _ => None,
    }
}

fn leaves<'a>(
    stmt: &'a mut TStmt,
    slot: usize,
    out: &mut Vec<(i64, &'a mut Vec<TStmt>)>,
    depth: usize,
) -> bool {
    let TStmt::If { then_body, else_body: Some(other), .. } = stmt else {
        return false;
    };
    for branch in [then_body, other] {
        if depth >= MAX_ARMS || out.len() >= MAX_ARMS {
            return false;
        }
        match branch.as_slice() {
            [TStmt::StoreLocal { slot: dst, value, .. }] if *dst == slot => {
                let TExprKind::IntLit(tag) = value.kind else { return false };
                out.push((tag, branch));
            }
            [TStmt::If { .. }] => {
                if !leaves(&mut branch[0], slot, out, depth + 1) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

pub(super) fn try_thread(producer: &mut TStmt, consumer: &TStmt) -> bool {
    let Some((slot, _)) = tag_test(consumer) else { return false };
    let mut paths = Vec::new();
    if !leaves(producer, slot, &mut paths, 0) {
        return false;
    }

    // Follow only tests on this slot against literals. Stop before any other
    // expression (including calls) so its side effects stay on the same path.
    let mut rest = std::slice::from_ref(consumer);
    let mut arms = Vec::new();
    while let [stmt @ TStmt::If { then_body, else_body, .. }] = rest {
        let Some((src, tag)) = tag_test(stmt) else { break };
        if src != slot || arms.len() >= MAX_ARMS {
            break;
        }
        arms.push((tag, then_body.as_slice()));
        rest = else_body.as_deref().unwrap_or_default();
    }

    // Never duplicate an arm. In particular a shared default may be large.
    let mut used = [false; MAX_ARMS + 1];
    let mut targets = Vec::with_capacity(paths.len());
    for (tag, _) in &paths {
        let index = arms.iter().position(|(key, _)| key == tag).unwrap_or(arms.len());
        if used[index] {
            return false;
        }
        used[index] = true;
        targets.push(arms.get(index).map_or(rest, |&(_, arm)| arm));
    }
    for ((_, path), target) in paths.into_iter().zip(targets) {
        path.extend_from_slice(target);
    }
    true
}
