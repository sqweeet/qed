use std::collections::HashMap;

use crate::sema::ir::{CheckedProgram, FlattenedBlock, StateTransition, StaticValue, TExpr, TExprKind, TStmt};

use super::prng::Prng;

/// Renames all internal non-entry functions to opaque local labels (`Lfn_<hex>`)
/// so no original module or function names leak into Mach-O/ELF symbol tables,
/// and enables stack frame zeroing on every function return.
pub fn hide_symbols_and_zero_stacks(program: &mut CheckedProgram, rng: &mut Prng) {
    let mut rename_map: HashMap<String, String> = HashMap::new();

    for func in &mut program.functions {
        func.zero_stack = true;
        if !func.is_entry_main {
            let tag = rng.next_u64() & 0xFFFF_FFFF;
            let hidden = format!("Lfn_{:08x}", tag);
            rename_map.insert(func.sym_name.clone(), hidden.clone());
            func.sym_name = hidden;
        }
    }

    for tfn in &mut program.tests {
        tfn.zero_stack = true;
        let tag = rng.next_u64() & 0xFFFF_FFFF;
        let hidden = format!("Lfn_{:08x}", tag);
        rename_map.insert(tfn.sym_name.clone(), hidden.clone());
        tfn.sym_name = hidden;
    }

    for data in &mut program.statics {
        let hidden = format!("Lfn_{:08x}", rng.next_u64() & 0xFFFF_FFFF);
        rename_map.insert(std::mem::replace(&mut data.sym, hidden.clone()), hidden);
    }
    for value in program.statics.iter_mut().flat_map(|data| &mut data.values) {
        if let StaticValue::Slice(sym) = value {
            *sym = rename_map[sym].clone();
        }
    }

    for func in &mut program.functions {
        rewrite_stmts(&mut func.body, &rename_map);
    }
    for tfn in &mut program.tests {
        rewrite_stmts(&mut tfn.body, &rename_map);
    }
}

fn rewrite_stmts(stmts: &mut [TStmt], map: &HashMap<String, String>) {
    for stmt in stmts {
        rewrite_stmt(stmt, map);
    }
}

fn rewrite_stmt(stmt: &mut TStmt, map: &HashMap<String, String>) {
    match stmt {
        TStmt::StoreLocal { value, .. } => rewrite_expr(value, map),
        TStmt::StoreIndex {
            base,
            index,
            value,
            ..
        } => {
            rewrite_expr(base, map);
            rewrite_expr(index, map);
            rewrite_expr(value, map);
        }
        TStmt::StoreField { base, value, .. } => {
            rewrite_expr(base, map);
            rewrite_expr(value, map);
        }
        TStmt::Expr(e) => rewrite_expr(e, map),
        TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => rewrite_expr(cond, map),
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            rewrite_expr(cond, map);
            rewrite_stmts(then_body, map);
            if let Some(eb) = else_body {
                rewrite_stmts(eb, map);
            }
        }
        TStmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            rewrite_expr(cond, map);
            for inv in invariants {
                rewrite_expr(&mut inv.expr, map);
            }
            rewrite_stmts(body, map);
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
                rewrite_stmt(i, map);
            }
            if let Some(c) = cond {
                rewrite_expr(c, map);
            }
            if let Some(s) = step {
                rewrite_stmt(s, map);
            }
            for inv in invariants {
                rewrite_expr(&mut inv.expr, map);
            }
            rewrite_stmts(body, map);
        }
        TStmt::Return {
            value,
            runtime_ensures,
            ..
        } => {
            if let Some(v) = value {
                rewrite_expr(v, map);
            }
            for ens in runtime_ensures {
                rewrite_expr(&mut ens.expr, map);
            }
        }
        TStmt::Block(stmts) | TStmt::Arena { body: stmts, .. } => rewrite_stmts(stmts, map),
        TStmt::Defer { stmt: inner, .. } => rewrite_stmt(inner, map),
        TStmt::StateMachine { blocks, .. } => {
            for blk in blocks.iter_mut() {
                rewrite_block(blk, map);
            }
        }
        TStmt::Break
        | TStmt::Continue
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. } => {}
    }
}

fn rewrite_block(blk: &mut FlattenedBlock, map: &HashMap<String, String>) {
    rewrite_stmts(&mut blk.stmts, map);
    if let StateTransition::Branch { cond, .. } = &mut blk.transition {
        rewrite_expr(cond, map);
    }
}

fn rewrite_expr(expr: &mut TExpr, map: &HashMap<String, String>) {
    match &mut expr.kind {
        TExprKind::Call {
            target_sym,
            args,
            runtime_requires,
            ..
        } => {
            if let Some(new_sym) = map.get(target_sym) {
                *target_sym = new_sym.clone();
            }
            for a in args {
                rewrite_expr(a, map);
            }
            for (r, _) in runtime_requires {
                rewrite_expr(r, map);
            }
        }
        TExprKind::FuncRef { target_sym } => {
            if let Some(new_sym) = map.get(target_sym) {
                *target_sym = new_sym.clone();
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            rewrite_expr(callee, map);
            for a in args {
                rewrite_expr(a, map);
            }
        }
        TExprKind::Unary { expr: inner, .. } | TExprKind::Cast { expr: inner, .. } => {
            rewrite_expr(inner, map);
        }
        TExprKind::Binary { lhs, rhs, .. } => {
            rewrite_expr(lhs, map);
            rewrite_expr(rhs, map);
        }
        TExprKind::BuiltinPrint { args, .. } => {
            for a in args {
                rewrite_expr(a, map);
            }
        }
        TExprKind::BuiltinFree { ptr_expr, .. } => rewrite_expr(ptr_expr, map),
        TExprKind::IndexLoad { base, index, .. } => {
            rewrite_expr(base, map);
            rewrite_expr(index, map);
        }
        TExprKind::FieldLoad { base, .. } => rewrite_expr(base, map),
        TExprKind::SliceLen { slice } | TExprKind::SlicePtr { slice } => rewrite_expr(slice, map),
        TExprKind::StrLen { expr: inner } => rewrite_expr(inner, map),
        TExprKind::StrBuild { parts, .. } => {
            for p in parts {
                rewrite_expr(p, map);
            }
        }
        TExprKind::NewArray { len, .. } | TExprKind::MakeSlice { len, .. } => {
            rewrite_expr(len, map);
        }
        TExprKind::ArrayLit { elems, .. } => {
            for e in elems {
                rewrite_expr(e, map);
            }
        }
        TExprKind::NewStruct { field_inits, .. } => {
            for (_, _, e) in field_inits {
                rewrite_expr(e, map);
            }
        }
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_)
        | TExprKind::Move { .. } => {}
    }
}
