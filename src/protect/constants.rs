use crate::sema::ir::{ConstEncoding, FlattenedBlock, StateTransition, TExpr, TExprKind, TStmt};

use super::prng::Prng;

pub fn encode_int_constant(val: i64, rng: &mut Prng) -> ConstEncoding {
    match rng.next_u64() % 3 {
        0 => {
            // Decode: (encoded - salt) ^ key == val
            let key = rng.next_i64();
            let salt = rng.next_i64();
            let encoded = (val ^ key).wrapping_add(salt);
            ConstEncoding::XorAdd { encoded, key, salt }
        }
        1 => {
            // Decode: (encoded ^ key) - salt == val
            let key = rng.next_i64();
            let salt = rng.next_i64();
            let encoded = val.wrapping_add(salt) ^ key;
            ConstEncoding::AddXor { encoded, key, salt }
        }
        _ => {
            // Decode: ((encoded ^ k1) + k2) ^ k3 == val
            let k1 = rng.next_i64();
            let k2 = rng.next_i64();
            let k3 = rng.next_i64();
            let encoded = (val ^ k3).wrapping_sub(k2) ^ k1;
            ConstEncoding::TripleMba {
                encoded,
                k1,
                k2,
                k3,
            }
        }
    }
}

pub fn obfuscate_stmts_constants(stmts: &mut [TStmt], rng: &mut Prng) {
    for stmt in stmts {
        obfuscate_stmt_constants(stmt, rng);
    }
}

fn obfuscate_stmt_constants(stmt: &mut TStmt, rng: &mut Prng) {
    match stmt {
        TStmt::StoreLocal { value, .. } => obfuscate_expr(value, rng),
        TStmt::StoreIndex { base, index, value, .. } => {
            obfuscate_expr(base, rng);
            obfuscate_expr(index, rng);
            obfuscate_expr(value, rng);
        }
        TStmt::StoreField { base, value, .. } => {
            obfuscate_expr(base, rng);
            obfuscate_expr(value, rng);
        }
        TStmt::Expr(e) => obfuscate_expr(e, rng),
        TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => obfuscate_expr(cond, rng),
        TStmt::If { cond, then_body, else_body, .. } => {
            obfuscate_expr(cond, rng);
            obfuscate_stmts_constants(then_body, rng);
            if let Some(eb) = else_body {
                obfuscate_stmts_constants(eb, rng);
            }
        }
        TStmt::While { cond, invariants, body, .. } => {
            obfuscate_expr(cond, rng);
            for inv in invariants {
                obfuscate_expr(&mut inv.expr, rng);
            }
            obfuscate_stmts_constants(body, rng);
        }
        TStmt::For { init, cond, step, invariants, body, .. } => {
            if let Some(i) = init {
                obfuscate_stmt_constants(i, rng);
            }
            if let Some(c) = cond {
                obfuscate_expr(c, rng);
            }
            if let Some(s) = step {
                obfuscate_stmt_constants(s, rng);
            }
            for inv in invariants {
                obfuscate_expr(&mut inv.expr, rng);
            }
            obfuscate_stmts_constants(body, rng);
        }
        TStmt::Return { value, runtime_ensures, .. } => {
            if let Some(v) = value {
                obfuscate_expr(v, rng);
            }
            for ens in runtime_ensures {
                obfuscate_expr(&mut ens.expr, rng);
            }
        }
        TStmt::Block(stmts) | TStmt::Arena { body: stmts, .. } => {
            obfuscate_stmts_constants(stmts, rng)
        }
        TStmt::Defer { stmt: inner, .. } => obfuscate_stmt_constants(inner, rng),
        TStmt::StateMachine { blocks, .. } => {
            for blk in blocks.iter_mut() {
                obfuscate_block(blk, rng);
            }
        }
        TStmt::Break
        | TStmt::Continue
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. } => {}
    }
}

fn obfuscate_block(blk: &mut FlattenedBlock, rng: &mut Prng) {
    obfuscate_stmts_constants(&mut blk.stmts, rng);
    if let StateTransition::Branch { cond, .. } = &mut blk.transition {
        obfuscate_expr(cond, rng);
    }
}

fn obfuscate_expr(expr: &mut TExpr, rng: &mut Prng) {
    match &mut expr.kind {
        TExprKind::IntLit(v) => {
            let enc = encode_int_constant(*v, rng);
            expr.kind = TExprKind::EncodedInt(enc);
        }
        TExprKind::Unary { expr: inner, .. } | TExprKind::Cast { expr: inner, .. } => {
            obfuscate_expr(inner, rng);
        }
        TExprKind::Binary { lhs, rhs, .. } => {
            obfuscate_expr(lhs, rng);
            obfuscate_expr(rhs, rng);
        }
        TExprKind::Call { args, runtime_requires, .. } => {
            for a in args {
                obfuscate_expr(a, rng);
            }
            for (req, _) in runtime_requires {
                obfuscate_expr(req, rng);
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            obfuscate_expr(callee, rng);
            for a in args {
                obfuscate_expr(a, rng);
            }
        }
        TExprKind::BuiltinPrint { args, .. } => {
            for a in args {
                obfuscate_expr(a, rng);
            }
        }
        TExprKind::BuiltinFree { ptr_expr, .. } => obfuscate_expr(ptr_expr, rng),
        TExprKind::IndexLoad { base, index, .. } => {
            obfuscate_expr(base, rng);
            obfuscate_expr(index, rng);
        }
        TExprKind::FieldLoad { base, .. } => obfuscate_expr(base, rng),
        TExprKind::SliceLen { slice } | TExprKind::SlicePtr { slice } => obfuscate_expr(slice, rng),
        TExprKind::StrLen { expr: inner } => obfuscate_expr(inner, rng),
        TExprKind::StrBuild { parts, .. } => {
            for p in parts {
                obfuscate_expr(p, rng);
            }
        }
        TExprKind::NewArray { len, .. } | TExprKind::MakeSlice { len, .. } => {
            obfuscate_expr(len, rng);
        }
        TExprKind::ArrayLit { elems, .. } => {
            for e in elems {
                obfuscate_expr(e, rng);
            }
        }
        TExprKind::NewStruct { field_inits, .. } => {
            for (_, _, fexpr) in field_inits {
                obfuscate_expr(fexpr, rng);
            }
        }
        TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_)
        | TExprKind::FuncRef { .. }
        | TExprKind::Move { .. } => {}
    }
}
