use std::collections::{HashMap, HashSet};

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

/// Performs constant folding, algebraic simplification, constant RHS canonicalization,
/// constant reassociation, and dead branch elimination.
pub fn fold_stmts(stmts: &mut Vec<TStmt>) {
    let old = std::mem::take(stmts);
    for mut stmt in old {
        fold_stmt(&mut stmt);
        match stmt {
            TStmt::If {
                cond: TExpr {
                    kind: TExprKind::BoolLit(true),
                    ..
                },
                then_body,
                ..
            } => {
                stmts.extend(then_body);
            }
            TStmt::If {
                cond: TExpr {
                    kind: TExprKind::BoolLit(false),
                    ..
                },
                else_body,
                ..
            } => {
                if let Some(eb) = else_body {
                    stmts.extend(eb);
                }
            }
            TStmt::While {
                cond: TExpr {
                    kind: TExprKind::BoolLit(false),
                    ..
                },
                ..
            } => {}
            other => stmts.push(other),
        }
    }
}

/// Returns true if evaluating `expr` has no observable side effects and cannot trap.
pub fn is_pure_expr(expr: &TExpr) -> bool {
    match &expr.kind {
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_)
        | TExprKind::FuncRef { .. } => true,
        TExprKind::Unary { expr: inner, .. } | TExprKind::Cast { expr: inner, .. } => {
            is_pure_expr(inner)
        }
        TExprKind::Binary {
            op,
            lhs,
            rhs,
            check_div_zero,
        } => {
            if op.divides() {
                if *check_div_zero {
                    return false;
                }
                if !matches!(rhs.kind, TExprKind::IntLit(v) if v != 0 && v != -1)
                    && !matches!(rhs.kind, TExprKind::FloatLit(_))
                {
                    return false;
                }
            }
            is_pure_expr(lhs) && is_pure_expr(rhs)
        }
        TExprKind::EncryptedStr { .. }
        | TExprKind::Call { .. }
        | TExprKind::BuiltinPrint { .. }
        | TExprKind::BuiltinFree { .. }
        | TExprKind::IndexLoad { .. }
        | TExprKind::FieldLoad { .. }
        | TExprKind::SliceLen { .. }
        | TExprKind::SlicePtr { .. }
        | TExprKind::StrLen { .. }
        | TExprKind::StrBuild { .. }
        | TExprKind::NewArray { .. }
        | TExprKind::MakeSlice { .. }
        | TExprKind::ArrayLit { .. }
        | TExprKind::NewStruct { .. }
        | TExprKind::CallIndirect { .. }
        | TExprKind::Move { .. } => false,
    }
}

/// Returns true if `expr` only reads locals/constants (cannot trap, call, or read heap memory).
pub fn is_local_only_expr(expr: &TExpr) -> bool {
    is_pure_expr(expr)
}

pub fn fold_stmt(stmt: &mut TStmt) {
    match stmt {
        TStmt::StoreLocal { value, .. } => fold_expr(value),
        TStmt::StoreIndex {
            base,
            index,
            value,
            ..
        } => {
            fold_expr(base);
            fold_expr(index);
            fold_expr(value);
        }
        TStmt::StoreField { base, value, .. } => {
            fold_expr(base);
            fold_expr(value);
        }
        TStmt::Expr(e) => fold_expr(e),
        TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => fold_expr(cond),
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            fold_expr(cond);
            fold_stmts(then_body);
            if let Some(eb) = else_body {
                fold_stmts(eb);
            }
        }
        TStmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            fold_expr(cond);
            for inv in invariants {
                fold_expr(&mut inv.expr);
            }
            fold_stmts(body);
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
                fold_stmt(i);
            }
            if let Some(c) = cond {
                fold_expr(c);
            }
            if let Some(s) = step {
                fold_stmt(s);
            }
            for inv in invariants {
                fold_expr(&mut inv.expr);
            }
            fold_stmts(body);
        }
        TStmt::Return {
            value,
            runtime_ensures,
            ..
        } => {
            if let Some(v) = value {
                fold_expr(v);
            }
            for ens in runtime_ensures {
                fold_expr(&mut ens.expr);
            }
        }
        TStmt::Block(stmts) | TStmt::Arena { body: stmts, .. } => fold_stmts(stmts),
        TStmt::Defer { stmt: inner, .. } => fold_stmt(inner),
        TStmt::Break
        | TStmt::Continue
        | TStmt::StateMachine { .. }
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. } => {}
    }
}

pub fn fold_expr(expr: &mut TExpr) {
    match &mut expr.kind {
        TExprKind::Unary { op, expr: inner } => {
            fold_expr(inner);
            match (*op, &mut inner.kind) {
                (UnaryOp::Neg, TExprKind::IntLit(v)) => {
                    expr.kind = TExprKind::IntLit(v.wrapping_neg());
                }
                (UnaryOp::Neg, TExprKind::FloatLit(v)) => {
                    expr.kind = TExprKind::FloatLit(-*v);
                }
                (UnaryOp::Not, TExprKind::BoolLit(b)) => {
                    expr.kind = TExprKind::BoolLit(!*b);
                }
                (UnaryOp::Not, TExprKind::Unary { op: UnaryOp::Not, expr: double_inner }) => {
                    let kept = double_inner.kind.clone();
                    expr.kind = kept;
                }
                // `!(a < b)` -> `a >= b` for integer/enum/bool/ptr/str comparisons (not float due to NaN)
                (
                    UnaryOp::Not,
                    TExprKind::Binary {
                        op: cmp_op,
                        lhs,
                        rhs,
                        check_div_zero,
                    },
                ) if !lhs.ty.is_float() => {
                    let inv = match *cmp_op {
                        BinOp::Eq => Some(BinOp::Neq),
                        BinOp::Neq => Some(BinOp::Eq),
                        BinOp::Lt => Some(BinOp::Gte),
                        BinOp::Lte => Some(BinOp::Gt),
                        BinOp::Gt => Some(BinOp::Lte),
                        BinOp::Gte => Some(BinOp::Lt),
                        BinOp::ULt => Some(BinOp::UGte),
                        BinOp::ULte => Some(BinOp::UGt),
                        BinOp::UGt => Some(BinOp::ULte),
                        BinOp::UGte => Some(BinOp::ULt),
                        _ => None,
                    };
                    if let Some(new_op) = inv {
                        let new_lhs = lhs.clone();
                        let new_rhs = rhs.clone();
                        let cdz = *check_div_zero;
                        expr.kind = TExprKind::Binary {
                            op: new_op,
                            lhs: new_lhs,
                            rhs: new_rhs,
                            check_div_zero: cdz,
                        };
                    }
                }
                (UnaryOp::BitNot, TExprKind::IntLit(v)) => {
                    let res = if expr.ty == Type::U8 { (!*v) & 255 } else { !*v };
                    expr.kind = TExprKind::IntLit(res);
                }
                _ => {}
            }
        }
        TExprKind::Binary {
            op,
            lhs,
            rhs,
            check_div_zero,
        } => {
            fold_expr(lhs);
            fold_expr(rhs);
            let ty_copy = expr.ty.clone();

            // Canonicalize integer/float/bool constants to RHS for commutative / flippable ops
            // (enables immediate instructions in both backends and constant reassociation!)
            let lhs_is_const = matches!(
                lhs.kind,
                TExprKind::IntLit(_) | TExprKind::FloatLit(_) | TExprKind::BoolLit(_)
            );
            let rhs_is_const = matches!(
                rhs.kind,
                TExprKind::IntLit(_) | TExprKind::FloatLit(_) | TExprKind::BoolLit(_)
            );
            if lhs_is_const && !rhs_is_const {
                let flipped = match *op {
                    BinOp::Add
                    | BinOp::Mul
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Eq
                    | BinOp::Neq => Some(*op),
                    BinOp::Lt if !lhs.ty.is_float() => Some(BinOp::Gt),
                    BinOp::Lte if !lhs.ty.is_float() => Some(BinOp::Gte),
                    BinOp::Gt if !lhs.ty.is_float() => Some(BinOp::Lt),
                    BinOp::Gte if !lhs.ty.is_float() => Some(BinOp::Lte),
                    BinOp::ULt => Some(BinOp::UGt),
                    BinOp::ULte => Some(BinOp::UGte),
                    BinOp::UGt => Some(BinOp::ULt),
                    BinOp::UGte => Some(BinOp::ULte),
                    _ => None,
                };
                if let Some(new_op) = flipped {
                    std::mem::swap(lhs, rhs);
                    *op = new_op;
                }
            }

            let op_copy = *op;

            // Constant-constant folding
            match (&lhs.kind, &rhs.kind) {
                (TExprKind::IntLit(a), TExprKind::IntLit(b)) => {
                    if let Some(folded) = fold_int_bin(op_copy, *a, *b, &ty_copy) {
                        expr.kind = folded;
                        return;
                    }
                }
                (TExprKind::FloatLit(a), TExprKind::FloatLit(b)) => {
                    if let Some(folded) = fold_float_bin(op_copy, *a, *b) {
                        expr.kind = folded;
                        return;
                    }
                }
                (TExprKind::BoolLit(a), TExprKind::BoolLit(b)) => {
                    let res = match op_copy {
                        BinOp::And => Some(*a && *b),
                        BinOp::Or => Some(*a || *b),
                        BinOp::Eq => Some(*a == *b),
                        BinOp::Neq => Some(*a != *b),
                        _ => None,
                    };
                    if let Some(r) = res {
                        expr.kind = TExprKind::BoolLit(r);
                        return;
                    }
                }
                _ => {}
            }

            // Boolean short-circuit identities
            match (op_copy, &lhs.kind, &rhs.kind) {
                (BinOp::And, TExprKind::BoolLit(true), _) => {
                    expr.kind = rhs.kind.clone();
                    return;
                }
                (BinOp::And, TExprKind::BoolLit(false), _) => {
                    expr.kind = TExprKind::BoolLit(false);
                    return;
                }
                (BinOp::And, _, TExprKind::BoolLit(true)) => {
                    expr.kind = lhs.kind.clone();
                    return;
                }
                (BinOp::Or, TExprKind::BoolLit(false), _) => {
                    expr.kind = rhs.kind.clone();
                    return;
                }
                (BinOp::Or, TExprKind::BoolLit(true), _) => {
                    expr.kind = TExprKind::BoolLit(true);
                    return;
                }
                (BinOp::Or, _, TExprKind::BoolLit(false)) => {
                    expr.kind = lhs.kind.clone();
                    return;
                }
                _ => {}
            }

            // Integer algebraic identities, reassociation, and strength reduction
            if ty_copy == Type::Int {
                // Reassociate `(x + c1) + c2 -> x + (c1 + c2)`, `(x - c1) - c2 -> x - (c1 + c2)`, etc.
                if let TExprKind::IntLit(c2) = rhs.kind {
                    if matches!(op_copy, BinOp::Add | BinOp::Sub) {
                        if let TExprKind::Binary {
                            op: inner_op @ (BinOp::Add | BinOp::Sub),
                            lhs: inner_lhs,
                            rhs: inner_rhs,
                            ..
                        } = &lhs.kind
                        {
                            if let TExprKind::IntLit(c1) = inner_rhs.kind {
                                let d1 = if *inner_op == BinOp::Add { c1 } else { c1.wrapping_neg() };
                                let d2 = if op_copy == BinOp::Add { c2 } else { c2.wrapping_neg() };
                                let combined = d1.wrapping_add(d2);
                                let base = inner_lhs.clone();
                                if combined == 0 {
                                    expr.kind = base.kind;
                                    return;
                                } else if combined > 0 {
                                    *op = BinOp::Add;
                                    *lhs = base;
                                    rhs.kind = TExprKind::IntLit(combined);
                                    return;
                                } else if combined != i64::MIN {
                                    *op = BinOp::Sub;
                                    *lhs = base;
                                    rhs.kind = TExprKind::IntLit(-combined);
                                    return;
                                }
                            }
                        }
                    }
                }

                // Self-identities for locals: `x - x -> 0`, `x ^ x -> 0`
                if let (TExprKind::LoadLocal(a), TExprKind::LoadLocal(b)) = (&lhs.kind, &rhs.kind) {
                    if a == b {
                        match op_copy {
                            BinOp::Sub | BinOp::BitXor => {
                                expr.kind = TExprKind::IntLit(0);
                                return;
                            }
                            BinOp::BitAnd | BinOp::BitOr => {
                                expr.kind = lhs.kind.clone();
                                return;
                            }
                            _ => {}
                        }
                    }
                }

                match (op_copy, &rhs.kind) {
                    (
                        BinOp::Add
                        | BinOp::Sub
                        | BinOp::BitOr
                        | BinOp::BitXor
                        | BinOp::Shl
                        | BinOp::Shr,
                        TExprKind::IntLit(0),
                    )
                    | (BinOp::Mul | BinOp::Div, TExprKind::IntLit(1)) => {
                        let kept = lhs.kind.clone();
                        expr.kind = kept;
                        return;
                    }
                    (BinOp::Mul | BinOp::BitAnd, TExprKind::IntLit(0)) if is_pure_expr(lhs) => {
                        expr.kind = TExprKind::IntLit(0);
                        return;
                    }
                    (BinOp::Add, TExprKind::IntLit(k)) if *k < 0 && *k != i64::MIN => {
                        *op = BinOp::Sub;
                        rhs.kind = TExprKind::IntLit(-*k);
                        return;
                    }
                    (BinOp::Sub, TExprKind::IntLit(k)) if *k < 0 && *k != i64::MIN => {
                        *op = BinOp::Add;
                        rhs.kind = TExprKind::IntLit(-*k);
                        return;
                    }
                    // Strength reduction: `x * 2^k` -> `x << k`
                    (BinOp::Mul, TExprKind::IntLit(k))
                        if *k > 1 && (*k as u64).is_power_of_two() =>
                    {
                        let shift = (*k as u64).trailing_zeros() as i64;
                        *op = BinOp::Shl;
                        rhs.kind = TExprKind::IntLit(shift);
                        return;
                    }
                    _ => {}
                }
            }

            // The same for `u64`, whose divisor 1 << 63 is a negative constant here.
            if let (BinOp::UDiv | BinOp::UMod, TExprKind::IntLit(k)) = (op_copy, &rhs.kind) {
                let k = *k as u64;
                if k.is_power_of_two() {
                    *check_div_zero = false;
                    (*op, rhs.kind) = match op_copy {
                        BinOp::UDiv => (BinOp::UShr, TExprKind::IntLit(k.trailing_zeros().into())),
                        _ => (BinOp::BitAnd, TExprKind::IntLit((k - 1) as i64)),
                    };
                    return;
                }
            }

            // Unsigned u8 strength reductions (safe because u8 is always non-negative 0..255)
            if ty_copy == Type::U8 {
                if let TExprKind::IntLit(k) = rhs.kind {
                    if op_copy == BinOp::Div && k > 0 && (k as u64).is_power_of_two() {
                        *op = BinOp::Shr;
                        rhs.kind = TExprKind::IntLit((k as u64).trailing_zeros() as i64);
                        *check_div_zero = false;
                        return;
                    }
                    if op_copy == BinOp::Mod && k > 0 && (k as u64).is_power_of_two() {
                        *op = BinOp::BitAnd;
                        rhs.kind = TExprKind::IntLit(k - 1);
                        *check_div_zero = false;
                        return;
                    }
                }
            }

            // IEEE-754 exact floating-point algebraic simplifications
            if ty_copy == Type::Float {
                if let TExprKind::FloatLit(k) = rhs.kind {
                    match op_copy {
                        BinOp::Mul if k == 1.0 => {
                            let kept = lhs.kind.clone();
                            expr.kind = kept;
                            return;
                        }
                        BinOp::Div if k == 1.0 => {
                            let kept = lhs.kind.clone();
                            expr.kind = kept;
                            return;
                        }
                        // Dividing by an exact power of 2 (within normal range) equals multiplying by its reciprocal!
                        BinOp::Div if is_exact_pow2_f64(k) => {
                            *op = BinOp::Mul;
                            rhs.kind = TExprKind::FloatLit(1.0 / k);
                            return;
                        }
                        _ => {}
                    }
                }
            }
        }
        TExprKind::Cast {
            expr: inner,
            from_ty,
            to_ty,
        } => {
            fold_expr(inner);
            if from_ty == to_ty {
                let kept = inner.kind.clone();
                expr.kind = kept;
                return;
            }
            match (&inner.kind, &*from_ty, &*to_ty) {
                (TExprKind::IntLit(v), Type::Int, Type::Float) => {
                    expr.kind = TExprKind::FloatLit(*v as f64);
                }
                (TExprKind::IntLit(v), Type::U8, Type::Float) => {
                    expr.kind = TExprKind::FloatLit((*v & 255) as f64);
                }
                (TExprKind::FloatLit(v), Type::Float, Type::Int) => {
                    expr.kind = TExprKind::IntLit(*v as i64);
                }
                (TExprKind::IntLit(v), Type::Int, Type::U8) => {
                    expr.kind = TExprKind::IntLit(*v & 255);
                }
                (TExprKind::IntLit(v), Type::U8, Type::Int) => {
                    expr.kind = TExprKind::IntLit(*v & 255);
                }
                (TExprKind::IntLit(v), Type::Int, Type::Narrow(n)) => {
                    expr.kind = TExprKind::IntLit(n.wrap(*v));
                }
                (TExprKind::IntLit(v), Type::Narrow(_), Type::Int) => {
                    expr.kind = TExprKind::IntLit(*v);
                }
                (TExprKind::IntLit(v), Type::Int | Type::U8 | Type::Narrow(_), Type::F32) => {
                    expr.kind = TExprKind::FloatLit(f64::from(from_ty.number(*v) as f32));
                }
                (TExprKind::IntLit(v), Type::Narrow(_), Type::Float) => {
                    expr.kind = TExprKind::FloatLit(from_ty.number(*v) as f64);
                }
                (TExprKind::FloatLit(v), Type::Float, Type::Narrow(_)) if to_ty.is_u64() => {
                    expr.kind = TExprKind::IntLit(*v as u64 as i64);
                }
                (TExprKind::FloatLit(v), Type::Float, Type::F32) => {
                    expr.kind = TExprKind::FloatLit(f64::from(*v as f32));
                }
                (TExprKind::FloatLit(v), Type::F32, Type::Float) => {
                    expr.kind = TExprKind::FloatLit(*v);
                }
                // `x as int as i32` for an `i32`, and `f32` in the same way.
                (TExprKind::Cast { expr: first, from_ty: Type::Narrow(n), .. }, Type::Int, Type::Narrow(m)) if n == m => {
                    let kept = first.kind.clone();
                    expr.kind = kept;
                }
                (TExprKind::Cast { expr: first, from_ty: Type::F32, .. }, Type::Float, Type::F32) => {
                    let kept = first.kind.clone();
                    expr.kind = kept;
                }
                _ => {}
            }
        }
        TExprKind::Call {
            args,
            runtime_requires,
            ..
        } => {
            for a in args {
                fold_expr(a);
            }
            for (r, _) in runtime_requires {
                fold_expr(r);
            }
        }
        TExprKind::BuiltinPrint { args, .. } => {
            for a in args {
                fold_expr(a);
            }
        }
        TExprKind::BuiltinFree { ptr_expr, .. } => fold_expr(ptr_expr),
        TExprKind::IndexLoad { base, index, .. } => {
            fold_expr(base);
            fold_expr(index);
        }
        TExprKind::FieldLoad { base, .. } => fold_expr(base),
        TExprKind::SliceLen { slice } | TExprKind::SlicePtr { slice } => fold_expr(slice),
        TExprKind::StrLen { expr: inner } => fold_expr(inner),
        TExprKind::StrBuild { parts, .. } => {
            for p in parts {
                fold_expr(p);
            }
        }
        TExprKind::NewArray { len, .. } | TExprKind::MakeSlice { len, .. } => fold_expr(len),
        TExprKind::ArrayLit { elems, .. } => {
            for e in elems {
                fold_expr(e);
            }
        }
        TExprKind::NewStruct { field_inits, .. } => {
            for (_, _, e) in field_inits {
                fold_expr(e);
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            fold_expr(callee);
            for a in args {
                fold_expr(a);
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
        | TExprKind::FuncRef { .. }
        | TExprKind::Move { .. } => {}
    }
}

fn is_exact_pow2_f64(v: f64) -> bool {
    if !v.is_finite() || v == 0.0 {
        return false;
    }
    let bits = v.to_bits();
    let mantissa = bits & ((1u64 << 52) - 1);
    let exp = ((bits >> 52) & 0x7FF) as i32;
    mantissa == 0 && (2..=2045).contains(&exp)
}

fn fold_int_bin(op: BinOp, a: i64, b: i64, res_ty: &Type) -> Option<TExprKind> {
    let mask = |v: i64| if *res_ty == Type::U8 { v & 255 } else { v };
    match op {
        BinOp::Add => Some(TExprKind::IntLit(mask(a.wrapping_add(b)))),
        BinOp::Sub => Some(TExprKind::IntLit(mask(a.wrapping_sub(b)))),
        BinOp::Mul => Some(TExprKind::IntLit(mask(a.wrapping_mul(b)))),
        BinOp::Div if b != 0 => Some(TExprKind::IntLit(mask(a.wrapping_div(b)))),
        BinOp::Mod if b != 0 => Some(TExprKind::IntLit(mask(a.wrapping_rem(b)))),
        BinOp::BitAnd => Some(TExprKind::IntLit(mask(a & b))),
        BinOp::BitOr => Some(TExprKind::IntLit(mask(a | b))),
        BinOp::BitXor => Some(TExprKind::IntLit(mask(a ^ b))),
        BinOp::Shl => Some(TExprKind::IntLit(mask(a.wrapping_shl(b as u32)))),
        BinOp::Shr => {
            let v = if *res_ty == Type::U8 {
                ((a as u64) >> (b as u32 & 63)) as i64
            } else {
                a.wrapping_shr(b as u32)
            };
            Some(TExprKind::IntLit(mask(v)))
        }
        BinOp::UDiv if b != 0 => Some(TExprKind::IntLit((a as u64 / b as u64) as i64)),
        BinOp::UMod if b != 0 => Some(TExprKind::IntLit((a as u64 % b as u64) as i64)),
        BinOp::UShr => Some(TExprKind::IntLit((a as u64).wrapping_shr(b as u32) as i64)),
        BinOp::ULt => Some(TExprKind::BoolLit((a as u64) < b as u64)),
        BinOp::ULte => Some(TExprKind::BoolLit(a as u64 <= b as u64)),
        BinOp::UGt => Some(TExprKind::BoolLit(a as u64 > b as u64)),
        BinOp::UGte => Some(TExprKind::BoolLit(a as u64 >= b as u64)),
        BinOp::Eq => Some(TExprKind::BoolLit(a == b)),
        BinOp::Neq => Some(TExprKind::BoolLit(a != b)),
        BinOp::Lt => Some(TExprKind::BoolLit(a < b)),
        BinOp::Lte => Some(TExprKind::BoolLit(a <= b)),
        BinOp::Gt => Some(TExprKind::BoolLit(a > b)),
        BinOp::Gte => Some(TExprKind::BoolLit(a >= b)),
        _ => None,
    }
}

fn fold_float_bin(op: BinOp, a: f64, b: f64) -> Option<TExprKind> {
    match op {
        BinOp::Add => Some(TExprKind::FloatLit(a + b)),
        BinOp::Sub => Some(TExprKind::FloatLit(a - b)),
        BinOp::Mul => Some(TExprKind::FloatLit(a * b)),
        BinOp::Div if b != 0.0 => Some(TExprKind::FloatLit(a / b)),
        BinOp::Eq => Some(TExprKind::BoolLit(a == b)),
        BinOp::Neq => Some(TExprKind::BoolLit(a != b)),
        BinOp::Lt => Some(TExprKind::BoolLit(a < b)),
        BinOp::Lte => Some(TExprKind::BoolLit(a <= b)),
        BinOp::Gt => Some(TExprKind::BoolLit(a > b)),
        BinOp::Gte => Some(TExprKind::BoolLit(a >= b)),
        _ => None,
    }
}

/// Helper: collect all local slots modified in a statement slice (shared across opt passes).
pub fn collect_written_slots(stmts: &[TStmt], out: &mut HashSet<usize>) {
    for s in stmts {
        collect_written_in_stmt(s, out);
    }
}

pub fn collect_written_in_stmt(stmt: &TStmt, out: &mut HashSet<usize>) {
    match stmt {
        TStmt::StoreLocal { slot, .. } => {
            out.insert(*slot);
        }
        TStmt::If {
            then_body,
            else_body,
            ..
        } => {
            collect_written_slots(then_body, out);
            if let Some(eb) = else_body {
                collect_written_slots(eb, out);
            }
        }
        TStmt::While { body, .. } => collect_written_slots(body, out),
        TStmt::For {
            init, step, body, ..
        } => {
            if let Some(i) = init {
                collect_written_in_stmt(i, out);
            }
            if let Some(s) = step {
                collect_written_in_stmt(s, out);
            }
            collect_written_slots(body, out);
        }
        TStmt::Block(inner) | TStmt::Arena { body: inner, .. } => collect_written_slots(inner, out),
        TStmt::Defer { stmt: inner, .. } => collect_written_in_stmt(inner, out),
        TStmt::DropPtr { slot, .. } | TStmt::DropSlice { slot, .. } => {
            out.insert(*slot);
        }
        TStmt::ArenaDestroy { arena_slot, .. } => {
            out.insert(*arena_slot);
        }
        TStmt::StateMachine {
            state_slot, blocks, ..
        } => {
            out.insert(*state_slot);
            for b in blocks {
                collect_written_slots(&b.stmts, out);
            }
        }
        TStmt::StoreIndex { .. }
        | TStmt::StoreField { .. }
        | TStmt::Expr(_)
        | TStmt::Prove { .. }
        | TStmt::Assert { .. }
        | TStmt::Return { .. }
        | TStmt::Break
        | TStmt::Continue => {}
    }
}

/// Helper: remap local slots in statements according to a slot map (or offset).
pub fn remap_stmts(stmts: &mut [TStmt], map: &HashMap<usize, usize>) {
    for s in stmts {
        remap_stmt(s, map);
    }
}

pub fn remap_stmt(stmt: &mut TStmt, map: &HashMap<usize, usize>) {
    match stmt {
        TStmt::StoreLocal { slot, value, .. } => {
            if let Some(&new_s) = map.get(slot) {
                *slot = new_s;
            }
            remap_expr(value, map);
        }
        TStmt::StoreIndex {
            base,
            index,
            value,
            ..
        } => {
            remap_expr(base, map);
            remap_expr(index, map);
            remap_expr(value, map);
        }
        TStmt::StoreField { base, value, .. } => {
            remap_expr(base, map);
            remap_expr(value, map);
        }
        TStmt::Expr(e) => remap_expr(e, map),
        TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => remap_expr(cond, map),
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            remap_expr(cond, map);
            remap_stmts(then_body, map);
            if let Some(eb) = else_body {
                remap_stmts(eb, map);
            }
        }
        TStmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            remap_expr(cond, map);
            for inv in invariants {
                remap_expr(&mut inv.expr, map);
            }
            remap_stmts(body, map);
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
                remap_stmt(i, map);
            }
            if let Some(c) = cond {
                remap_expr(c, map);
            }
            if let Some(s) = step {
                remap_stmt(s, map);
            }
            for inv in invariants {
                remap_expr(&mut inv.expr, map);
            }
            remap_stmts(body, map);
        }
        TStmt::Return {
            value,
            runtime_ensures,
            ..
        } => {
            if let Some(v) = value {
                remap_expr(v, map);
            }
            for ens in runtime_ensures {
                remap_expr(&mut ens.expr, map);
            }
        }
        TStmt::Block(inner) => remap_stmts(inner, map),
        TStmt::Arena {
            arena_slot, body, ..
        } => {
            if let Some(&new_s) = map.get(arena_slot) {
                *arena_slot = new_s;
            }
            remap_stmts(body, map);
        }
        TStmt::Defer { stmt: inner, .. } => remap_stmt(inner, map),
        TStmt::DropPtr { slot, .. } | TStmt::DropSlice { slot, .. } => {
            if let Some(&new_s) = map.get(slot) {
                *slot = new_s;
            }
        }
        TStmt::ArenaDestroy { arena_slot, .. } => {
            if let Some(&new_s) = map.get(arena_slot) {
                *arena_slot = new_s;
            }
        }
        TStmt::Break | TStmt::Continue | TStmt::StateMachine { .. } => {}
    }
}

pub fn remap_expr(expr: &mut TExpr, map: &HashMap<usize, usize>) {
    match &mut expr.kind {
        TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => {
            if let Some(&new_s) = map.get(slot) {
                *slot = new_s;
            }
        }
        TExprKind::Unary { expr: inner, .. } | TExprKind::Cast { expr: inner, .. } => {
            remap_expr(inner, map);
        }
        TExprKind::Binary { lhs, rhs, .. } => {
            remap_expr(lhs, map);
            remap_expr(rhs, map);
        }
        TExprKind::Call {
            args,
            runtime_requires,
            ..
        } => {
            for a in args {
                remap_expr(a, map);
            }
            for (r, _) in runtime_requires {
                remap_expr(r, map);
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            remap_expr(callee, map);
            for a in args {
                remap_expr(a, map);
            }
        }
        TExprKind::FuncRef { .. } => {}
        TExprKind::BuiltinPrint { args, .. } => {
            for a in args {
                remap_expr(a, map);
            }
        }
        TExprKind::BuiltinFree { ptr_expr, .. } => remap_expr(ptr_expr, map),
        TExprKind::IndexLoad { base, index, .. } => {
            remap_expr(base, map);
            remap_expr(index, map);
        }
        TExprKind::FieldLoad { base, .. } => remap_expr(base, map),
        TExprKind::SliceLen { slice } | TExprKind::SlicePtr { slice } => remap_expr(slice, map),
        TExprKind::StrLen { expr: inner } => remap_expr(inner, map),
        TExprKind::StrBuild { parts, arena_slot, .. } => {
            if let Some(s) = arena_slot {
                if let Some(&new_s) = map.get(s) {
                    *s = new_s;
                }
            }
            for p in parts {
                remap_expr(p, map);
            }
        }
        TExprKind::NewArray {
            len, arena_slot, ..
        }
        | TExprKind::MakeSlice {
            len, arena_slot, ..
        } => {
            if let Some(s) = arena_slot {
                if let Some(&new_s) = map.get(s) {
                    *s = new_s;
                }
            }
            remap_expr(len, map);
        }
        TExprKind::ArrayLit {
            elems, arena_slot, ..
        } => {
            if let Some(s) = arena_slot {
                if let Some(&new_s) = map.get(s) {
                    *s = new_s;
                }
            }
            for e in elems {
                remap_expr(e, map);
            }
        }
        TExprKind::NewStruct {
            field_inits,
            arena_slot,
            ..
        } => {
            if let Some(s) = arena_slot {
                if let Some(&new_s) = map.get(s) {
                    *s = new_s;
                }
            }
            for (_, _, e) in field_inits {
                remap_expr(e, map);
            }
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

pub fn dummy_bool(b: bool) -> TExpr {
    TExpr {
        kind: TExprKind::BoolLit(b),
        ty: Type::Bool,
        span: Span::dummy(),
    }
}
