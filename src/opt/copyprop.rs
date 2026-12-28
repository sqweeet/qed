use std::collections::{HashMap, HashSet};

use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::fold::{collect_written_slots, is_pure_expr};

#[derive(Debug, Clone, PartialEq)]
enum PropVal {
    Int(i64),
    Float(u64), // store bits for exact Eq comparison
    Bool(bool),
    Local(usize),
    Function(String),
}

/// After an outer helper is inlined its callback parameter can have a
/// single known value. Reuse normal branch joins and loop invalidation.
pub(super) fn expose_callbacks(func: &mut TFunction) {
    if func.slot_types.iter().any(|t| matches!(t, Type::Fn { .. })) {
        prop_stmts(&mut func.body, &mut HashMap::new(), &func.slot_types);
    }
}

/// Runs control-flow-aware constant & copy propagation, single-use temp store coalescing,
/// and dead local store elimination.
pub fn propagate_and_eliminate_dead_stores(func: &mut TFunction) {
    if func.body.is_empty() {
        return;
    }
    let mut env = HashMap::new();
    prop_stmts(&mut func.body, &mut env, &func.slot_types);

    // Coalesce `tmp = expr; dst = tmp;` when `tmp` is only ever read once in the entire function
    let mut read_counts: HashMap<usize, usize> = HashMap::new();
    count_reads_in_stmts(&func.body, &mut read_counts);
    if let Some(rs) = func.result_slot {
        if has_any_runtime_ensures(&func.body) {
            *read_counts.entry(rs).or_insert(0) += 2;
        }
    }
    coalesce_temp_stores(&mut func.body, &read_counts, &func.slot_types);

    // Eliminate stores to local slots that are never read (up to 4 passes for chains of dead temps)
    for _ in 0..4 {
        let mut read_slots = HashSet::new();
        collect_read_slots(&func.body, &mut read_slots);
        if let Some(rs) = func.result_slot {
            if has_any_runtime_ensures(&func.body) {
                read_slots.insert(rs);
            }
        }
        let removed = eliminate_dead_stores(&mut func.body, &read_slots);
        if !removed {
            break;
        }
    }
}

fn prop_stmts(stmts: &mut [TStmt], env: &mut HashMap<usize, PropVal>, slot_types: &[Type]) {
    for stmt in stmts.iter_mut() {
        prop_stmt(stmt, env, slot_types);
    }
}

fn invalidate_slot(env: &mut HashMap<usize, PropVal>, slot: usize) {
    env.remove(&slot);
    env.retain(|_, v| !matches!(v, PropVal::Local(src) if *src == slot));
}

fn intersect_env(
    a: &HashMap<usize, PropVal>,
    b: &HashMap<usize, PropVal>,
) -> HashMap<usize, PropVal> {
    let mut out = HashMap::new();
    for (k, va) in a {
        if let Some(vb) = b.get(k) {
            if va == vb {
                out.insert(*k, va.clone());
            }
        }
    }
    out
}

fn prop_stmt(stmt: &mut TStmt, env: &mut HashMap<usize, PropVal>, slot_types: &[Type]) {
    match stmt {
        TStmt::StoreLocal { slot, value, .. } => {
            prop_expr(value, env);
            let s = *slot;
            invalidate_slot(env, s);
            match &value.kind {
                TExprKind::IntLit(v) => {
                    env.insert(s, PropVal::Int(*v));
                }
                TExprKind::FloatLit(v) => {
                    env.insert(s, PropVal::Float(v.to_bits()));
                }
                TExprKind::BoolLit(b) => {
                    env.insert(s, PropVal::Bool(*b));
                }
                TExprKind::FuncRef { target_sym } => {
                    env.insert(s, PropVal::Function(target_sym.clone()));
                }
                TExprKind::LoadLocal(src) if *src != s => {
                    if slot_types.get(s) == slot_types.get(*src) {
                        env.insert(s, PropVal::Local(*src));
                    }
                }
                _ => {}
            }
        }
        TStmt::StoreIndex {
            base,
            index,
            value,
            ..
        } => {
            prop_expr(base, env);
            prop_expr(index, env);
            prop_expr(value, env);
        }
        TStmt::StoreField { base, value, .. } => {
            prop_expr(base, env);
            prop_expr(value, env);
        }
        TStmt::Expr(e) => prop_expr(e, env),
        TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => prop_expr(cond, env),
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            prop_expr(cond, env);
            let mut then_env = env.clone();
            prop_stmts(then_body, &mut then_env, slot_types);
            let then_exits = ends_with_jump(then_body);
            if let Some(eb) = else_body {
                let mut else_env = env.clone();
                prop_stmts(eb, &mut else_env, slot_types);
                let else_exits = ends_with_jump(eb);
                *env = match (then_exits, else_exits) {
                    (true, false) => else_env,
                    (false, true) => then_env,
                    _ => intersect_env(&then_env, &else_env),
                };
            } else if !then_exits {
                *env = intersect_env(env, &then_env);
            }
        }
        TStmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            let mut written = HashSet::new();
            collect_written_slots(body, &mut written);
            for w in &written {
                invalidate_slot(env, *w);
            }
            prop_expr(cond, env);
            for inv in invariants {
                prop_expr(&mut inv.expr, env);
            }
            let mut body_env = env.clone();
            prop_stmts(body, &mut body_env, slot_types);
        }
        TStmt::For {
            init,
            cond,
            step,
            invariants,
            body,
            ..
        } => {
            if let Some(i) = init {
                prop_stmt(i, env, slot_types);
            }
            let mut written = HashSet::new();
            if let Some(s) = step {
                super::fold::collect_written_in_stmt(s, &mut written);
            }
            collect_written_slots(body, &mut written);
            for w in &written {
                invalidate_slot(env, *w);
            }
            if let Some(c) = cond {
                prop_expr(c, env);
            }
            for inv in invariants {
                prop_expr(&mut inv.expr, env);
            }
            let mut body_env = env.clone();
            prop_stmts(body, &mut body_env, slot_types);
            if let Some(s) = step {
                let mut step_env = env.clone();
                prop_stmt(s, &mut step_env, slot_types);
            }
        }
        TStmt::Return {
            value,
            runtime_ensures,
            ..
        } => {
            if let Some(v) = value {
                prop_expr(v, env);
            }
            for ens in runtime_ensures {
                prop_expr(&mut ens.expr, env);
            }
        }
        TStmt::Block(inner) | TStmt::Arena { body: inner, .. } => {
            prop_stmts(inner, env, slot_types)
        }
        TStmt::Defer { stmt: inner, .. } => prop_stmt(inner, env, slot_types),
        TStmt::DropPtr { slot, .. } | TStmt::DropSlice { slot, .. } => {
            invalidate_slot(env, *slot);
        }
        TStmt::ArenaDestroy { arena_slot, .. } => {
            invalidate_slot(env, *arena_slot);
        }
        TStmt::Break | TStmt::Continue | TStmt::StateMachine { .. } => {
            env.clear();
        }
    }
}

fn ends_with_jump(stmts: &[TStmt]) -> bool {
    matches!(
        stmts.last(),
        Some(TStmt::Return { .. } | TStmt::Break | TStmt::Continue)
    )
}

fn prop_expr(expr: &mut TExpr, env: &HashMap<usize, PropVal>) {
    match &mut expr.kind {
        TExprKind::LoadLocal(slot) => {
            if let Some(val) = env.get(slot) {
                match val {
                    PropVal::Int(v) => expr.kind = TExprKind::IntLit(*v),
                    PropVal::Float(bits) => expr.kind = TExprKind::FloatLit(f64::from_bits(*bits)),
                    PropVal::Bool(b) => expr.kind = TExprKind::BoolLit(*b),
                    PropVal::Local(src) => *slot = *src,
                    PropVal::Function(sym) => {
                        expr.kind = TExprKind::FuncRef { target_sym: sym.clone() };
                    }
                }
            }
        }
        TExprKind::Unary { expr: inner, .. } | TExprKind::Cast { expr: inner, .. } => {
            prop_expr(inner, env);
        }
        TExprKind::Binary { lhs, rhs, .. } => {
            prop_expr(lhs, env);
            prop_expr(rhs, env);
        }
        TExprKind::Call {
            args,
            runtime_requires,
            ..
        } => {
            for a in args {
                prop_expr(a, env);
            }
            for (r, _) in runtime_requires {
                prop_expr(r, env);
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            prop_expr(callee, env);
            for a in args {
                prop_expr(a, env);
            }
        }
        TExprKind::FuncRef { .. } => {}
        TExprKind::BuiltinPrint { args, .. } => {
            for a in args {
                prop_expr(a, env);
            }
        }
        TExprKind::BuiltinFree { ptr_expr, .. } => prop_expr(ptr_expr, env),
        TExprKind::IndexLoad { base, index, .. } => {
            prop_expr(base, env);
            prop_expr(index, env);
        }
        TExprKind::FieldLoad { base, .. } => prop_expr(base, env),
        TExprKind::SliceLen { slice } | TExprKind::SlicePtr { slice } => prop_expr(slice, env),
        TExprKind::StrLen { expr: inner } => prop_expr(inner, env),
        TExprKind::StrBuild { parts, .. } => {
            for p in parts {
                prop_expr(p, env);
            }
        }
        TExprKind::NewArray { len, .. } | TExprKind::MakeSlice { len, .. } => prop_expr(len, env),
        TExprKind::ArrayLit { elems, .. } => {
            for e in elems {
                prop_expr(e, env);
            }
        }
        TExprKind::NewStruct { field_inits, .. } => {
            for (_, _, e) in field_inits {
                prop_expr(e, env);
            }
        }
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit
        | TExprKind::Move { .. } => {}
    }
}

fn has_any_runtime_ensures(stmts: &[TStmt]) -> bool {
    for s in stmts {
        match s {
            TStmt::Return {
                runtime_ensures, ..
            } if !runtime_ensures.is_empty() => return true,
            TStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if has_any_runtime_ensures(then_body)
                    || else_body
                        .as_deref()
                        .is_some_and(has_any_runtime_ensures)
                {
                    return true;
                }
            }
            TStmt::While { body, .. } | TStmt::For { body, .. } | TStmt::Block(body) => {
                if has_any_runtime_ensures(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn collect_read_slots(stmts: &[TStmt], reads: &mut HashSet<usize>) {
    for s in stmts {
        collect_read_in_stmt(s, reads);
    }
}

fn collect_read_in_stmt(stmt: &TStmt, reads: &mut HashSet<usize>) {
    match stmt {
        TStmt::StoreLocal { value, .. } => collect_read_in_expr(value, reads),
        TStmt::StoreIndex {
            base,
            index,
            value,
            ..
        } => {
            collect_read_in_expr(base, reads);
            collect_read_in_expr(index, reads);
            collect_read_in_expr(value, reads);
        }
        TStmt::StoreField { base, value, .. } => {
            collect_read_in_expr(base, reads);
            collect_read_in_expr(value, reads);
        }
        TStmt::Expr(e) => collect_read_in_expr(e, reads),
        TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => {
            collect_read_in_expr(cond, reads);
        }
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            collect_read_in_expr(cond, reads);
            collect_read_slots(then_body, reads);
            if let Some(eb) = else_body {
                collect_read_slots(eb, reads);
            }
        }
        TStmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            collect_read_in_expr(cond, reads);
            for inv in invariants {
                collect_read_in_expr(&inv.expr, reads);
            }
            collect_read_slots(body, reads);
        }
        TStmt::For {
            init,
            cond,
            step,
            invariants,
            body,
            ..
        } => {
            if let Some(i) = init {
                collect_read_in_stmt(i, reads);
            }
            if let Some(c) = cond {
                collect_read_in_expr(c, reads);
            }
            if let Some(s) = step {
                collect_read_in_stmt(s, reads);
            }
            for inv in invariants {
                collect_read_in_expr(&inv.expr, reads);
            }
            collect_read_slots(body, reads);
        }
        TStmt::Return {
            value,
            runtime_ensures,
            ..
        } => {
            if let Some(v) = value {
                collect_read_in_expr(v, reads);
            }
            for ens in runtime_ensures {
                collect_read_in_expr(&ens.expr, reads);
            }
        }
        TStmt::Block(inner) | TStmt::Arena { body: inner, .. } => collect_read_slots(inner, reads),
        TStmt::Defer { stmt: inner, .. } => collect_read_in_stmt(inner, reads),
        TStmt::DropPtr { slot, .. } | TStmt::DropSlice { slot, .. } => {
            reads.insert(*slot);
        }
        TStmt::ArenaDestroy { arena_slot, .. } => {
            reads.insert(*arena_slot);
        }
        TStmt::StateMachine {
            state_slot, blocks, ..
        } => {
            reads.insert(*state_slot);
            for b in blocks {
                collect_read_slots(&b.stmts, reads);
            }
        }
        TStmt::Break | TStmt::Continue => {}
    }
}

fn collect_read_in_expr(expr: &TExpr, reads: &mut HashSet<usize>) {
    match &expr.kind {
        TExprKind::LoadLocal(slot) => {
            reads.insert(*slot);
        }
        TExprKind::Unary { expr: inner, .. } | TExprKind::Cast { expr: inner, .. } => {
            collect_read_in_expr(inner, reads);
        }
        TExprKind::Binary { lhs, rhs, .. } => {
            collect_read_in_expr(lhs, reads);
            collect_read_in_expr(rhs, reads);
        }
        TExprKind::Call {
            args,
            runtime_requires,
            ..
        } => {
            for a in args {
                collect_read_in_expr(a, reads);
            }
            for (r, _) in runtime_requires {
                collect_read_in_expr(r, reads);
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            collect_read_in_expr(callee, reads);
            for a in args {
                collect_read_in_expr(a, reads);
            }
        }
        TExprKind::FuncRef { .. } => {}
        TExprKind::BuiltinPrint { args, .. } => {
            for a in args {
                collect_read_in_expr(a, reads);
            }
        }
        TExprKind::BuiltinFree { ptr_expr, .. } => collect_read_in_expr(ptr_expr, reads),
        TExprKind::IndexLoad { base, index, .. } => {
            collect_read_in_expr(base, reads);
            collect_read_in_expr(index, reads);
        }
        TExprKind::FieldLoad { base, .. } => collect_read_in_expr(base, reads),
        TExprKind::SliceLen { slice } | TExprKind::SlicePtr { slice } => {
            collect_read_in_expr(slice, reads);
        }
        TExprKind::StrLen { expr: inner } => collect_read_in_expr(inner, reads),
        TExprKind::StrBuild { parts, arena_slot, .. } => {
            if let Some(s) = arena_slot {
                reads.insert(*s);
            }
            for p in parts {
                collect_read_in_expr(p, reads);
            }
        }
        TExprKind::NewArray {
            len, arena_slot, ..
        }
        | TExprKind::MakeSlice {
            len, arena_slot, ..
        } => {
            if let Some(s) = arena_slot {
                reads.insert(*s);
            }
            collect_read_in_expr(len, reads);
        }
        TExprKind::ArrayLit {
            elems, arena_slot, ..
        } => {
            if let Some(s) = arena_slot {
                reads.insert(*s);
            }
            for e in elems {
                collect_read_in_expr(e, reads);
            }
        }
        TExprKind::NewStruct {
            field_inits,
            arena_slot,
            ..
        } => {
            if let Some(s) = arena_slot {
                reads.insert(*s);
            }
            for (_, _, e) in field_inits {
                collect_read_in_expr(e, reads);
            }
        }
        TExprKind::Move { slot } => {
            reads.insert(*slot);
        }
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit => {}
    }
}

fn eliminate_dead_stores(stmts: &mut Vec<TStmt>, reads: &HashSet<usize>) -> bool {
    let mut changed = false;
    let old = std::mem::take(stmts);
    for stmt in old {
        match stmt {
            TStmt::StoreLocal { slot, value, span } => {
                if !reads.contains(&slot) && is_pure_expr(&value) {
                    changed = true;
                    continue;
                }
                // Eliminate self-assignment `x = x`
                if matches!(value.kind, TExprKind::LoadLocal(src) if src == slot) {
                    changed = true;
                    continue;
                }
                stmts.push(TStmt::StoreLocal { slot, value, span });
            }
            TStmt::If {
                cond,
                mut then_body,
                mut else_body,
                span,
            } => {
                changed |= eliminate_dead_stores(&mut then_body, reads);
                if let Some(ref mut eb) = else_body {
                    changed |= eliminate_dead_stores(eb, reads);
                }
                let branch = TStmt::If { cond, then_body, else_body, span };
                if let Some(prev @ TStmt::If { .. }) = stmts.last_mut() {
                    if super::thread::try_thread(prev, &branch) {
                        changed = true;
                        continue;
                    }
                }
                stmts.push(branch);
            }
            TStmt::While {
                cond,
                invariants,
                mut body,
                span,
            } => {
                changed |= eliminate_dead_stores(&mut body, reads);
                stmts.push(TStmt::While {
                    cond,
                    invariants,
                    body,
                    span,
                });
            }
            TStmt::For {
                init,
                cond,
                step,
                invariants,
                mut body,
                span,
                iter_source,
            } => {
                changed |= eliminate_dead_stores(&mut body, reads);
                stmts.push(TStmt::For {
                    init,
                    cond,
                    step,
                    invariants,
                    body,
                    span,
                    iter_source,
                });
            }
            TStmt::Block(mut inner) => {
                changed |= eliminate_dead_stores(&mut inner, reads);
                stmts.push(TStmt::Block(inner));
            }
            other => stmts.push(other),
        }
    }
    changed
}

pub(crate) fn count_reads_in_stmts(stmts: &[TStmt], counts: &mut HashMap<usize, usize>) {
    for s in stmts {
        count_reads_in_stmt(s, counts);
    }
}

fn count_reads_in_stmt(stmt: &TStmt, counts: &mut HashMap<usize, usize>) {
    match stmt {
        TStmt::StoreLocal { value, .. } => count_reads_in_expr(value, counts),
        TStmt::StoreIndex {
            base, index, value, ..
        } => {
            count_reads_in_expr(base, counts);
            count_reads_in_expr(index, counts);
            count_reads_in_expr(value, counts);
        }
        TStmt::StoreField { base, value, .. } => {
            count_reads_in_expr(base, counts);
            count_reads_in_expr(value, counts);
        }
        TStmt::Expr(e) => count_reads_in_expr(e, counts),
        TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => count_reads_in_expr(cond, counts),
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            count_reads_in_expr(cond, counts);
            count_reads_in_stmts(then_body, counts);
            if let Some(eb) = else_body {
                count_reads_in_stmts(eb, counts);
            }
        }
        TStmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            count_reads_in_expr(cond, counts);
            for inv in invariants {
                count_reads_in_expr(&inv.expr, counts);
            }
            count_reads_in_stmts(body, counts);
        }
        TStmt::For {
            init,
            cond,
            step,
            invariants,
            body,
            ..
        } => {
            if let Some(i) = init {
                count_reads_in_stmt(i, counts);
            }
            if let Some(c) = cond {
                count_reads_in_expr(c, counts);
            }
            if let Some(s) = step {
                count_reads_in_stmt(s, counts);
            }
            for inv in invariants {
                count_reads_in_expr(&inv.expr, counts);
            }
            count_reads_in_stmts(body, counts);
        }
        TStmt::Return {
            value,
            runtime_ensures,
            ..
        } => {
            if let Some(v) = value {
                count_reads_in_expr(v, counts);
            }
            for ens in runtime_ensures {
                count_reads_in_expr(&ens.expr, counts);
            }
        }
        TStmt::Block(inner) | TStmt::Arena { body: inner, .. } => {
            count_reads_in_stmts(inner, counts);
        }
        TStmt::Defer { stmt: inner, .. } => count_reads_in_stmt(inner, counts),
        TStmt::DropPtr { slot, .. } | TStmt::DropSlice { slot, .. } => {
            *counts.entry(*slot).or_insert(0) += 2;
        }
        TStmt::ArenaDestroy { arena_slot, .. } => {
            *counts.entry(*arena_slot).or_insert(0) += 2;
        }
        TStmt::StateMachine {
            state_slot, blocks, ..
        } => {
            *counts.entry(*state_slot).or_insert(0) += 2;
            for b in blocks {
                count_reads_in_stmts(&b.stmts, counts);
            }
        }
        TStmt::Break | TStmt::Continue => {}
    }
}

fn count_reads_in_expr(expr: &TExpr, counts: &mut HashMap<usize, usize>) {
    match &expr.kind {
        TExprKind::LoadLocal(s) => {
            *counts.entry(*s).or_insert(0) += 1;
        }
        TExprKind::Move { slot: s } => {
            *counts.entry(*s).or_insert(0) += 2;
        }
        TExprKind::Unary { expr: i, .. }
        | TExprKind::Cast { expr: i, .. }
        | TExprKind::FieldLoad { base: i, .. }
        | TExprKind::SliceLen { slice: i }
        | TExprKind::SlicePtr { slice: i }
        | TExprKind::StrLen { expr: i }
        | TExprKind::BuiltinFree { ptr_expr: i, .. } => count_reads_in_expr(i, counts),
        TExprKind::StrBuild { parts, arena_slot, .. } => {
            if let Some(s) = arena_slot {
                *counts.entry(*s).or_insert(0) += 2;
            }
            for p in parts {
                count_reads_in_expr(p, counts);
            }
        }
        TExprKind::NewArray {
            len, arena_slot, ..
        }
        | TExprKind::MakeSlice {
            len, arena_slot, ..
        } => {
            if let Some(s) = arena_slot {
                *counts.entry(*s).or_insert(0) += 2;
            }
            count_reads_in_expr(len, counts);
        }
        TExprKind::ArrayLit {
            elems, arena_slot, ..
        } => {
            if let Some(s) = arena_slot {
                *counts.entry(*s).or_insert(0) += 2;
            }
            for e in elems {
                count_reads_in_expr(e, counts);
            }
        }
        TExprKind::NewStruct {
            field_inits,
            arena_slot,
            ..
        } => {
            if let Some(s) = arena_slot {
                *counts.entry(*s).or_insert(0) += 2;
            }
            for (_, _, e) in field_inits {
                count_reads_in_expr(e, counts);
            }
        }
        TExprKind::Binary { lhs, rhs, .. } | TExprKind::IndexLoad { base: lhs, index: rhs, .. } => {
            count_reads_in_expr(lhs, counts);
            count_reads_in_expr(rhs, counts);
        }
        TExprKind::Call {
            args,
            runtime_requires,
            ..
        } => {
            for a in args {
                count_reads_in_expr(a, counts);
            }
            for (r, _) in runtime_requires {
                count_reads_in_expr(r, counts);
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            count_reads_in_expr(callee, counts);
            for a in args {
                count_reads_in_expr(a, counts);
            }
        }
        TExprKind::FuncRef { .. } => {}
        TExprKind::BuiltinPrint { args, .. } => {
            for a in args {
                count_reads_in_expr(a, counts);
            }
        }
        _ => {}
    }
}

fn coalesce_temp_stores(
    stmts: &mut Vec<TStmt>,
    counts: &HashMap<usize, usize>,
    slot_types: &[Type],
) {
    for stmt in stmts.iter_mut() {
        match stmt {
            TStmt::If {
                then_body,
                else_body,
                ..
            } => {
                coalesce_temp_stores(then_body, counts, slot_types);
                if let Some(eb) = else_body {
                    coalesce_temp_stores(eb, counts, slot_types);
                }
            }
            TStmt::While { body, .. } | TStmt::For { body, .. } | TStmt::Block(body) => {
                coalesce_temp_stores(body, counts, slot_types);
            }
            _ => {}
        }
    }

    let old = std::mem::take(stmts);
    let mut iter = old.into_iter().peekable();
    while let Some(stmt) = iter.next() {
        if let TStmt::StoreLocal {
            slot: tmp,
            value: _,
            span: _,
        } = &stmt
        {
            let tmp_slot = *tmp;
            if counts.get(&tmp_slot).copied().unwrap_or(0) == 1 {
                let can_merge = matches!(
                    iter.peek(),
                    Some(TStmt::StoreLocal {
                        slot: dst,
                        value: TExpr { kind: TExprKind::LoadLocal(src), .. },
                        ..
                    }) if *src == tmp_slot && slot_types.get(*dst) == slot_types.get(tmp_slot)
                );
                if can_merge {
                    let TStmt::StoreLocal { value: val, .. } = stmt else {
                        unreachable!()
                    };
                    let next = iter.next().unwrap();
                    let TStmt::StoreLocal { slot: dst, span, .. } = next else {
                        unreachable!()
                    };
                    stmts.push(TStmt::StoreLocal {
                        slot: dst,
                        value: val,
                        span,
                    });
                    continue;
                }
            }
        }
        stmts.push(stmt);
    }
}
