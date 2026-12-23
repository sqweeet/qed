use std::collections::HashMap;

use crate::sema::ir::{CheckedProgram, StructLayout, TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;
use super::state::type_has_drop;

#[derive(Debug, Clone)]
pub(super) struct FnMemSummary {
    pub returns_owned: bool,
    /// True if a return path yields a borrowed heap element/reference (not ownership).
    pub returns_borrowed: bool,
    /// True if the body may mutate struct fields / owned buffer contents.
    pub mutates_struct: bool,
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
                returns_borrowed: false,
                mutates_struct: stmts_mutate_struct(&func.body, &HashMap::new()),
                consumes_param: consumes,
            },
        );
    }

    // A caller may be any number of wrappers away from the allocation.
    // Ownership, consumption and mutation only grow. Borrowed returns are
    // derived from ownership and the fixed function body.
    loop {
        let prev = map.clone();
        let mut changed = false;
        for func in &program.functions {
            let can_return_heap = matches!(
                func.return_type,
                Type::Slice(_) | Type::Pointer(_) | Type::Str
            ) || matches!(&func.return_type, Type::Enum(k, _)
                if program.struct_layouts.get(k).map(|l| l.is_data_enum && type_has_drop(&func.return_type, &program.struct_layouts)).unwrap_or(false));
            let new_mutates = stmts_mutate_struct(&func.body, &prev);
            if let Some(entry) = map.get_mut(&func.key) {
                if entry.mutates_struct != new_mutates {
                    entry.mutates_struct = new_mutates;
                    changed = true;
                }
            }
            if can_return_heap {
                let ret_owned = fn_returns_owned(func, &prev);
                let ret_borrowed = !ret_owned && fn_returns_borrowed(func);
                if let Some(entry) = map.get_mut(&func.key) {
                    if entry.returns_owned != ret_owned {
                        entry.returns_owned = ret_owned;
                        changed = true;
                    }
                    if entry.returns_borrowed != ret_borrowed {
                        entry.returns_borrowed = ret_borrowed;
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

fn stmts_mutate_struct(
    stmts: &[TStmt],
    summaries: &HashMap<String, FnMemSummary>,
) -> bool {
    stmts.iter().any(|s| stmt_mutates_struct(s, summaries))
}

fn stmt_mutates_struct(stmt: &TStmt, summaries: &HashMap<String, FnMemSummary>) -> bool {
    match stmt {
        TStmt::StoreField { .. } => true,
        TStmt::StoreIndex { base, index, value, .. } => {
            // Writing through a field-backed buffer (e.g., Vec.data[i]) mutates the container.
            matches!(base.kind, TExprKind::FieldLoad { .. })
                || expr_calls_mutator(base, summaries)
                || expr_calls_mutator(index, summaries)
                || expr_calls_mutator(value, summaries)
                || matches!(base.ty, Type::Slice(_))
        }
        TStmt::StoreLocal { value, .. } | TStmt::Expr(value) => {
            expr_calls_mutator(value, summaries)
        }
        TStmt::If { cond, then_body, else_body, .. } => {
            expr_calls_mutator(cond, summaries)
                || stmts_mutate_struct(then_body, summaries)
                || else_body
                    .as_deref()
                    .map(|b| stmts_mutate_struct(b, summaries))
                    .unwrap_or(false)
        }
        TStmt::While { cond, body, .. } => {
            expr_calls_mutator(cond, summaries) || stmts_mutate_struct(body, summaries)
        }
        TStmt::For { init, cond, step, body, .. } => {
            init.as_deref()
                .map(|s| stmt_mutates_struct(s, summaries))
                .unwrap_or(false)
                || cond
                    .as_ref()
                    .map(|c| expr_calls_mutator(c, summaries))
                    .unwrap_or(false)
                || step
                    .as_deref()
                    .map(|s| stmt_mutates_struct(s, summaries))
                    .unwrap_or(false)
                || stmts_mutate_struct(body, summaries)
        }
        TStmt::Block(inner) | TStmt::Arena { body: inner, .. } => {
            stmts_mutate_struct(inner, summaries)
        }
        TStmt::Defer { stmt: inner, .. } => stmt_mutates_struct(inner, summaries),
        TStmt::Return { value: Some(v), .. } => expr_calls_mutator(v, summaries),
        _ => false,
    }
}

fn expr_calls_mutator(expr: &TExpr, summaries: &HashMap<String, FnMemSummary>) -> bool {
    match &expr.kind {
        TExprKind::Call { callee_key, args, .. } => {
            summaries
                .get(callee_key)
                .map(|s| s.mutates_struct || s.consumes_param.iter().any(|c| *c))
                .unwrap_or(false)
                || args.iter().any(|a| expr_calls_mutator(a, summaries))
        }
        TExprKind::Unary { expr: inner, .. }
        | TExprKind::Cast { expr: inner, .. }
        | TExprKind::BuiltinFree { ptr_expr: inner, .. }
        | TExprKind::SliceLen { slice: inner }
        | TExprKind::SlicePtr { slice: inner }
        | TExprKind::StrLen { expr: inner }
        | TExprKind::NewArray { len: inner, .. }
        | TExprKind::MakeSlice { len: inner, .. } => expr_calls_mutator(inner, summaries),
        TExprKind::Binary { lhs, rhs, .. } => {
            expr_calls_mutator(lhs, summaries) || expr_calls_mutator(rhs, summaries)
        }
        TExprKind::BuiltinPrint { args, .. } => {
            args.iter().any(|a| expr_calls_mutator(a, summaries))
        }
        TExprKind::IndexLoad { base, index, .. } => {
            expr_calls_mutator(base, summaries) || expr_calls_mutator(index, summaries)
        }
        TExprKind::FieldLoad { base, .. } => expr_calls_mutator(base, summaries),
        TExprKind::StrBuild { parts, .. } => parts.iter().any(|p| expr_calls_mutator(p, summaries)),
        TExprKind::ArrayLit { elems, .. } => {
            elems.iter().any(|e| expr_calls_mutator(e, summaries))
        }
        TExprKind::NewStruct { field_inits, .. } => field_inits
            .iter()
            .any(|(_, _, e)| expr_calls_mutator(e, summaries)),
        _ => false,
    }
}

fn fn_returns_borrowed(func: &TFunction) -> bool {
    let owned_param_slots: std::collections::HashSet<usize> = func
        .params
        .iter()
        .enumerate()
        .filter(|(i, _)| func.param_owned.get(*i).copied().unwrap_or(false))
        .map(|(_, (_, slot, _))| *slot)
        .collect();
    fn is_borrow_expr(expr: &TExpr, _owned_params: &std::collections::HashSet<usize>) -> bool {
        match &expr.kind {
            TExprKind::IndexLoad { .. }
            | TExprKind::FieldLoad { .. }
            | TExprKind::SlicePtr { .. } => true,
            TExprKind::Cast { expr: inner, .. } => is_borrow_expr(inner, _owned_params),
            _ => false,
        }
    }
    let mut found = false;
    fn scan(
        stmts: &[TStmt],
        found: &mut bool,
        owned_params: &std::collections::HashSet<usize>,
    ) {
        for s in stmts {
            match s {
                TStmt::Return { value: Some(v), .. } => {
                    if is_borrow_expr(v, owned_params) {
                        *found = true;
                    }
                }
                TStmt::If { then_body, else_body, .. } => {
                    scan(then_body, found, owned_params);
                    if let Some(eb) = else_body {
                        scan(eb, found, owned_params);
                    }
                }
                TStmt::While { body, .. }
                | TStmt::For { body, .. }
                | TStmt::Block(body)
                | TStmt::Arena { body, .. } => scan(body, found, owned_params),
                _ => {}
            }
        }
    }
    scan(&func.body, &mut found, &owned_param_slots);
    found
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
