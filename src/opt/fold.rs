use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

/// Performs constant folding, algebraic simplification, and constant branch elimination.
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
            } => {
                // Dead loop
            }
            other => stmts.push(other),
        }
    }
}

fn fold_stmt(stmt: &mut TStmt) {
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
        TStmt::Block(stmts) => fold_stmts(stmts),
        TStmt::Break | TStmt::Continue | TStmt::StateMachine { .. } => {}
    }
}

fn fold_expr(expr: &mut TExpr) {
    match &mut expr.kind {
        TExprKind::Unary { op, expr: inner } => {
            fold_expr(inner);
            match (*op, &inner.kind) {
                (UnaryOp::Neg, TExprKind::IntLit(v)) => {
                    expr.kind = TExprKind::IntLit(v.wrapping_neg());
                }
                (UnaryOp::Neg, TExprKind::FloatLit(v)) => {
                    expr.kind = TExprKind::FloatLit(-*v);
                }
                (UnaryOp::Not, TExprKind::BoolLit(b)) => {
                    expr.kind = TExprKind::BoolLit(!*b);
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
            check_div_zero: _,
        } => {
            fold_expr(lhs);
            fold_expr(rhs);
            let op_copy = *op;
            let ty_copy = expr.ty.clone();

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

            // Algebraic identities (only when pure / no side effects dropped)
            if ty_copy == Type::Int {
                match (op_copy, &rhs.kind) {
                    (BinOp::Add | BinOp::Sub | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr, TExprKind::IntLit(0))
                    | (BinOp::Mul | BinOp::Div, TExprKind::IntLit(1)) => {
                        let kept = lhs.kind.clone();
                        expr.kind = kept;
                        return;
                    }
                    // Strength reduction: `x * 2^k` -> `x << k`
                    (BinOp::Mul, TExprKind::IntLit(k)) if *k > 1 && (*k as u64).is_power_of_two() => {
                        let shift = (*k as u64).trailing_zeros() as i64;
                        *op = BinOp::Shl;
                        rhs.kind = TExprKind::IntLit(shift);
                        return;
                    }
                    _ => {}
                }
            }
        }
        TExprKind::Cast { expr: inner, from_ty, to_ty } => {
            fold_expr(inner);
            match (&inner.kind, from_ty, to_ty) {
                (TExprKind::IntLit(v), Type::Int, Type::Float) => {
                    expr.kind = TExprKind::FloatLit(*v as f64);
                }
                (TExprKind::FloatLit(v), Type::Float, Type::Int) => {
                    expr.kind = TExprKind::IntLit(*v as i64);
                }
                (TExprKind::IntLit(v), Type::Int, Type::U8) => {
                    expr.kind = TExprKind::IntLit(*v & 255);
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
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_) => {}
    }
}

fn fold_int_bin(op: BinOp, a: i64, b: i64, res_ty: &Type) -> Option<TExprKind> {
    let mask = |v: i64| if *res_ty == Type::U8 { v & 255 } else { v };
    match op {
        BinOp::Add => Some(TExprKind::IntLit(mask(a.wrapping_add(b)))),
        BinOp::Sub => Some(TExprKind::IntLit(mask(a.wrapping_sub(b)))),
        BinOp::Mul => Some(TExprKind::IntLit(mask(a.wrapping_mul(b)))),
        BinOp::Div if b != 0 && !(a == i64::MIN && b == -1) => Some(TExprKind::IntLit(mask(a / b))),
        BinOp::Mod if b != 0 && !(a == i64::MIN && b == -1) => Some(TExprKind::IntLit(mask(a % b))),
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
