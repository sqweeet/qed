use std::collections::HashMap;

use crate::sema::ir::{CheckedProgram, TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

#[derive(Debug, Clone)]
pub(super) struct FnMemSummary {
    pub returns_owned: bool,
    pub consumes_param: Vec<bool>,
}

/// Computes whole-program ownership summaries for every QED function:
/// - `consumes_param[i]`: true if param `i` is declared `own` OR directly freed inside the body
/// - `returns_owned`: true if the function returns a freshly heap-allocated pointer/slice
pub(super) fn compute_summaries(program: &CheckedProgram) -> HashMap<String, FnMemSummary> {
    let mut map: HashMap<String, FnMemSummary> = HashMap::new();

    // Seed with explicit `own` params + direct `free(param)` detection
    for func in &program.functions {
        let mut consumes = func.param_owned.clone();
        if consumes.len() < func.params.len() {
            consumes.resize(func.params.len(), false);
        }
        for (idx, (_, slot, _)) in func.params.iter().enumerate() {
            if stmts_directly_free_slot(&func.body, *slot) {
                consumes[idx] = true;
            }
        }
        map.insert(
            func.key.clone(),
            FnMemSummary {
                returns_owned: false,
                consumes_param: consumes,
            },
        );
    }

    // Fixed-point propagation (4 iterations suffices for any typical call chain)
    for _ in 0..4 {
        let prev = map.clone();
        let mut changed = false;
        for func in &program.functions {
            let can_return_owned = matches!(func.return_type, Type::Slice(_) | Type::Pointer(_));
            if !can_return_owned {
                continue;
            }
            let ret_owned = fn_returns_owned(func, &prev);
            if let Some(entry) = map.get_mut(&func.key) {
                if entry.returns_owned != ret_owned {
                    entry.returns_owned = ret_owned;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    map
}

fn fn_returns_owned(func: &TFunction, summaries: &HashMap<String, FnMemSummary>) -> bool {
    let mut owned_slots = vec![false; func.slot_types.len()];
    for (idx, (_, slot, _)) in func.params.iter().enumerate() {
        if func.param_owned.get(idx).copied().unwrap_or(false) {
            owned_slots[*slot] = true;
        }
    }
    let mut has_any_return = false;
    let mut all_returns_owned = true;
    scan_returns_in_stmts(
        &func.body,
        &mut owned_slots,
        summaries,
        &mut has_any_return,
        &mut all_returns_owned,
    );
    has_any_return && all_returns_owned
}

fn scan_returns_in_stmts(
    stmts: &[TStmt],
    owned_slots: &mut [bool],
    summaries: &HashMap<String, FnMemSummary>,
    has_any: &mut bool,
    all_owned: &mut bool,
) {
    for stmt in stmts {
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                if expr_produces_owned(value, owned_slots, summaries) {
                    owned_slots[*slot] = true;
                }
            }
            TStmt::Return { value: Some(v), .. } => {
                *has_any = true;
                let is_owned_or_null = matches!(v.kind, TExprKind::NullLit)
                    || expr_produces_owned(v, owned_slots, summaries);
                if !is_owned_or_null {
                    *all_owned = false;
                }
            }
            TStmt::If {
                then_body,
                else_body,
                ..
            } => {
                scan_returns_in_stmts(then_body, owned_slots, summaries, has_any, all_owned);
                if let Some(eb) = else_body {
                    scan_returns_in_stmts(eb, owned_slots, summaries, has_any, all_owned);
                }
            }
            TStmt::While { body, .. }
            | TStmt::For { body, .. }
            | TStmt::Block(body)
            | TStmt::Arena { body, .. } => {
                scan_returns_in_stmts(body, owned_slots, summaries, has_any, all_owned);
            }
            _ => {}
        }
    }
}

fn expr_produces_owned(
    expr: &TExpr,
    owned_slots: &[bool],
    summaries: &HashMap<String, FnMemSummary>,
) -> bool {
    match &expr.kind {
        TExprKind::NewArray { .. }
        | TExprKind::MakeSlice { .. }
        | TExprKind::ArrayLit { .. }
        | TExprKind::NewStruct { .. } => true,
        TExprKind::LoadLocal(s) | TExprKind::Move { slot: s } => {
            owned_slots.get(*s).copied().unwrap_or(false)
        }
        TExprKind::Call { callee_key, .. } => summaries
            .get(callee_key)
            .map(|s| s.returns_owned)
            .unwrap_or(false),
        _ => false,
    }
}

fn stmts_directly_free_slot(stmts: &[TStmt], target_slot: usize) -> bool {
    for stmt in stmts {
        match stmt {
            TStmt::Expr(e) if expr_frees_slot(e, target_slot) => return true,
            TStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_directly_free_slot(then_body, target_slot) {
                    return true;
                }
                if let Some(eb) = else_body {
                    if stmts_directly_free_slot(eb, target_slot) {
                        return true;
                    }
                }
            }
            TStmt::While { body, .. }
            | TStmt::For { body, .. }
            | TStmt::Block(body)
            | TStmt::Arena { body, .. } => {
                if stmts_directly_free_slot(body, target_slot) {
                    return true;
                }
            }
            TStmt::Defer { stmt: inner, .. } => {
                if stmts_directly_free_slot(std::slice::from_ref(inner.as_ref()), target_slot) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_frees_slot(expr: &TExpr, target_slot: usize) -> bool {
    if let TExprKind::BuiltinFree { ptr_expr, .. } = &expr.kind {
        return matches!(
            ptr_expr.kind,
            TExprKind::LoadLocal(s) | TExprKind::Move { slot: s } if s == target_slot
        );
    }
    false
}
