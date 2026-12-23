use crate::sema::ir::{FlattenedBlock, StateTransition, TExpr, TExprKind, TStmt};

use super::prng::Prng;

/// Encrypts every string literal in the IR using a per-string rolling XOR stream
/// `enc[i] = byte[i] ^ (key + i * step)` (including the NUL terminator).
pub fn encrypt_stmts_strings(stmts: &mut [TStmt], rng: &mut Prng) {
    for stmt in stmts {
        encrypt_stmt(stmt, rng);
    }
}

fn encrypt_stmt(stmt: &mut TStmt, rng: &mut Prng) {
    match stmt {
        TStmt::StoreLocal { value, .. } => encrypt_expr(value, rng),
        TStmt::StoreIndex {
            base,
            index,
            value,
            ..
        } => {
            encrypt_expr(base, rng);
            encrypt_expr(index, rng);
            encrypt_expr(value, rng);
        }
        TStmt::StoreField { base, value, .. } => {
            encrypt_expr(base, rng);
            encrypt_expr(value, rng);
        }
        TStmt::Expr(e) => encrypt_expr(e, rng),
        TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => encrypt_expr(cond, rng),
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            encrypt_expr(cond, rng);
            encrypt_stmts_strings(then_body, rng);
            if let Some(eb) = else_body {
                encrypt_stmts_strings(eb, rng);
            }
        }
        TStmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            encrypt_expr(cond, rng);
            for inv in invariants {
                encrypt_expr(&mut inv.expr, rng);
            }
            encrypt_stmts_strings(body, rng);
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
                encrypt_stmt(i, rng);
            }
            if let Some(c) = cond {
                encrypt_expr(c, rng);
            }
            if let Some(s) = step {
                encrypt_stmt(s, rng);
            }
            for inv in invariants {
                encrypt_expr(&mut inv.expr, rng);
            }
            encrypt_stmts_strings(body, rng);
        }
        TStmt::Return {
            value,
            runtime_ensures,
            ..
        } => {
            if let Some(v) = value {
                encrypt_expr(v, rng);
            }
            for ens in runtime_ensures {
                encrypt_expr(&mut ens.expr, rng);
            }
        }
        TStmt::Block(stmts) | TStmt::Arena { body: stmts, .. } => encrypt_stmts_strings(stmts, rng),
        TStmt::Defer { stmt: inner, .. } => encrypt_stmt(inner, rng),
        TStmt::StateMachine { blocks, .. } => {
            for blk in blocks.iter_mut() {
                encrypt_block(blk, rng);
            }
        }
        TStmt::Break
        | TStmt::Continue
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. } => {}
    }
}

fn encrypt_block(blk: &mut FlattenedBlock, rng: &mut Prng) {
    encrypt_stmts_strings(&mut blk.stmts, rng);
    if let StateTransition::Branch { cond, .. } = &mut blk.transition {
        encrypt_expr(cond, rng);
    }
}

fn encrypt_expr(expr: &mut TExpr, rng: &mut Prng) {
    match &mut expr.kind {
        TExprKind::StrLit(s) => {
            let key = ((rng.next_u64() & 0xFF) as u8) | 0x21;
            let step = ((rng.next_u64() & 0x7F) as u8) | 0x05;
            let mut raw = s.as_bytes().to_vec();
            raw.push(0); // NUL terminator also encrypted!
            let bytes: Vec<u8> = raw
                .into_iter()
                .enumerate()
                .map(|(i, b)| b ^ key.wrapping_add((i as u8).wrapping_mul(step)))
                .collect();
            expr.kind = TExprKind::EncryptedStr { bytes, key, step };
        }
        TExprKind::Unary { expr: inner, .. } | TExprKind::Cast { expr: inner, .. } => {
            encrypt_expr(inner, rng);
        }
        TExprKind::Binary { lhs, rhs, .. } => {
            encrypt_expr(lhs, rng);
            encrypt_expr(rhs, rng);
        }
        TExprKind::Call {
            args,
            runtime_requires,
            ..
        } => {
            for a in args {
                encrypt_expr(a, rng);
            }
            for (r, _) in runtime_requires {
                encrypt_expr(r, rng);
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            encrypt_expr(callee, rng);
            for a in args {
                encrypt_expr(a, rng);
            }
        }
        TExprKind::BuiltinPrint { args, .. } => {
            for a in args {
                encrypt_expr(a, rng);
            }
        }
        TExprKind::BuiltinFree { ptr_expr, .. } => encrypt_expr(ptr_expr, rng),
        TExprKind::IndexLoad { base, index, .. } => {
            encrypt_expr(base, rng);
            encrypt_expr(index, rng);
        }
        TExprKind::FieldLoad { base, .. } => encrypt_expr(base, rng),
        TExprKind::SliceLen { slice } | TExprKind::SlicePtr { slice } => encrypt_expr(slice, rng),
        TExprKind::StrLen { expr: inner } => encrypt_expr(inner, rng),
        TExprKind::StrBuild { parts, .. } => {
            for p in parts {
                encrypt_expr(p, rng);
            }
        }
        TExprKind::NewArray { len, .. } | TExprKind::MakeSlice { len, .. } => {
            encrypt_expr(len, rng);
        }
        TExprKind::ArrayLit { elems, .. } => {
            for e in elems {
                encrypt_expr(e, rng);
            }
        }
        TExprKind::NewStruct { field_inits, .. } => {
            for (_, _, e) in field_inits {
                encrypt_expr(e, rng);
            }
        }
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_)
        | TExprKind::FuncRef { .. }
        | TExprKind::Move { .. } => {}
    }
}
