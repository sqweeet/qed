use std::collections::HashMap;

use crate::sema::ir::{CheckedProgram, StructLayout, TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

#[derive(Debug, Clone)]
pub(super) struct FnMemSummary {
    pub returns_owned: bool,
    pub consumes_param: Vec<bool>,
}

/// Computes whole-program ownership summaries for every QED function:
/// - `consumes_param[i]`: true if param `i` is declared `own`, directly freed, or stored into
///   an owning struct field / heap pointer array (e.g. `Vec.push`, `make_node`)
/// - `returns_owned`: true if every return path returns a freshly heap-allocated pointer/slice/str
pub(super) fn compute_summaries(program: &CheckedProgram) -> HashMap<String, FnMemSummary> {
    let mut map: HashMap<String, FnMemSummary> = HashMap::new();

    // Seed with explicit `own` params + direct `free(param)` + heap-storage escape detection
    for func in &program.functions {
        let mut consumes = func.param_owned.clone();
        if consumes.len() < func.params.len() {
            consumes.resize(func.params.len(), false);
        }
        for (idx, (_, slot, pty)) in func.params.iter().enumerate() {
            let is_heap_ty = matches!(pty, Type::Pointer(_) | Type::Slice(_) | Type::Str);
            if stmts_directly_free_slot(&func.body, *slot)
                || (is_heap_ty
                    && stmts_store_slot_into_owned_heap(&func.body, *slot, &program.struct_layouts))
            {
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
            let can_return_owned = matches!(
                func.return_type,
                Type::Slice(_) | Type::Pointer(_) | Type::Str
            );
            if can_return_owned {
                let ret_owned = fn_returns_owned(func, &prev);
                if let Some(entry) = map.get_mut(&func.key) {
                    if entry.returns_owned != ret_owned {
                        entry.returns_owned = ret_owned;
                        changed = true;
                    }
                }
            }
            // Propagate `consumes_param` through wrapper calls (e.g., fn add(v, x) { v.push(x); })
            for (idx, (_, slot, pty)) in func.params.iter().enumerate() {
                if !matches!(pty, Type::Pointer(_) | Type::Slice(_) | Type::Str) {
                    continue;
                }
                if !prev[&func.key].consumes_param[idx]
                    && stmts_pass_slot_to_consuming_call(&func.body, *slot, &prev)
                {
                    if let Some(entry) = map.get_mut(&func.key) {
                        entry.consumes_param[idx] = true;
                        changed = true;
                    }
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
        | TExprKind::NewStruct { .. }
        | TExprKind::StrBuild { .. } => true,
        TExprKind::LoadLocal(s) | TExprKind::Move { slot: s } => {
            owned_slots.get(*s).copied().unwrap_or(false)
        }
        TExprKind::Cast { expr: inner, .. } => expr_produces_owned(inner, owned_slots, summaries),
        TExprKind::Call { callee_key, .. } => summaries
            .get(callee_key)
            .map(|s| s.returns_owned)
            .unwrap_or(false),
        _ => false,
    }
}

fn expr_is_slot(expr: &TExpr, target_slot: usize) -> bool {
    match &expr.kind {
        TExprKind::LoadLocal(s) | TExprKind::Move { slot: s } => *s == target_slot,
        TExprKind::Cast { expr: inner, .. } => expr_is_slot(inner, target_slot),
        _ => false,
    }
}

fn stmts_store_slot_into_owned_heap(
    stmts: &[TStmt],
    target_slot: usize,
    layouts: &HashMap<String, StructLayout>,
) -> bool {
    for stmt in stmts {
        match stmt {
            TStmt::StoreIndex { elem_ty, value, .. } => {
                if matches!(elem_ty, Type::Pointer(_) | Type::Slice(_) | Type::Str)
                    && expr_is_slot(value, target_slot)
                {
                    return true;
                }
                if expr_stores_slot_in_owned_struct(value, target_slot, layouts) {
                    return true;
                }
            }
            TStmt::StoreField {
                base,
                offset,
                value,
                ..
            } => {
                let is_owned_field = match &base.ty {
                    Type::Pointer(inner) => match inner.as_ref() {
                        Type::Struct(Some(m), sname) => layouts
                            .get(&format!("{}::{}", m, sname))
                            .map(|l| l.owned_fields.iter().any(|(o, _)| *o == *offset))
                            .unwrap_or(false),
                        _ => false,
                    },
                    _ => false,
                };
                if is_owned_field && expr_is_slot(value, target_slot) {
                    return true;
                }
                if expr_stores_slot_in_owned_struct(value, target_slot, layouts) {
                    return true;
                }
            }
            TStmt::StoreLocal { value, .. }
            | TStmt::Expr(value)
            | TStmt::Return {
                value: Some(value), ..
            } => {
                if expr_stores_slot_in_owned_struct(value, target_slot, layouts) {
                    return true;
                }
            }
            TStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_store_slot_into_owned_heap(then_body, target_slot, layouts) {
                    return true;
                }
                if let Some(eb) = else_body {
                    if stmts_store_slot_into_owned_heap(eb, target_slot, layouts) {
                        return true;
                    }
                }
            }
            TStmt::While { body, .. }
            | TStmt::For { body, .. }
            | TStmt::Block(body)
            | TStmt::Arena { body, .. } => {
                if stmts_store_slot_into_owned_heap(body, target_slot, layouts) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_stores_slot_in_owned_struct(
    expr: &TExpr,
    target_slot: usize,
    layouts: &HashMap<String, StructLayout>,
) -> bool {
    if let TExprKind::NewStruct {
        struct_key,
        field_inits,
        ..
    } = &expr.kind
    {
        let layout = layouts.get(struct_key);
        for (off, _, fexpr) in field_inits {
            let is_owned_field = layout
                .map(|l| l.owned_fields.iter().any(|(o, _)| *o == *off))
                .unwrap_or(false);
            if is_owned_field && expr_is_slot(fexpr, target_slot) {
                return true;
            }
            if expr_stores_slot_in_owned_struct(fexpr, target_slot, layouts) {
                return true;
            }
        }
    }
    false
}

fn stmts_pass_slot_to_consuming_call(
    stmts: &[TStmt],
    target_slot: usize,
    summaries: &HashMap<String, FnMemSummary>,
) -> bool {
    for stmt in stmts {
        match stmt {
            TStmt::StoreLocal { value, .. }
            | TStmt::Expr(value)
            | TStmt::Return {
                value: Some(value), ..
            }
            | TStmt::StoreField { value, .. }
            | TStmt::StoreIndex { value, .. } => {
                if expr_passes_slot_to_consuming_call(value, target_slot, summaries) {
                    return true;
                }
            }
            TStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_pass_slot_to_consuming_call(then_body, target_slot, summaries) {
                    return true;
                }
                if let Some(eb) = else_body {
                    if stmts_pass_slot_to_consuming_call(eb, target_slot, summaries) {
                        return true;
                    }
                }
            }
            TStmt::While { body, .. }
            | TStmt::For { body, .. }
            | TStmt::Block(body)
            | TStmt::Arena { body, .. } => {
                if stmts_pass_slot_to_consuming_call(body, target_slot, summaries) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_passes_slot_to_consuming_call(
    expr: &TExpr,
    target_slot: usize,
    summaries: &HashMap<String, FnMemSummary>,
) -> bool {
    if let TExprKind::Call {
        callee_key, args, ..
    } = &expr.kind
    {
        if let Some(sum) = summaries.get(callee_key) {
            for (idx, a) in args.iter().enumerate() {
                if sum.consumes_param.get(idx).copied().unwrap_or(false)
                    && expr_is_slot(a, target_slot)
                {
                    return true;
                }
            }
        }
        for a in args {
            if expr_passes_slot_to_consuming_call(a, target_slot, summaries) {
                return true;
            }
        }
    }
    false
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
