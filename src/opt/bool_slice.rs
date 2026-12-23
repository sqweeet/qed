//! Shrink private zero-filled bool buffers whose only stores are true/false.
//! This is the final IR pass. The expression types stay bool and bool[];
//! only the storage widths used by allocation, indexing and cleanup change.
//! Every reference to a candidate must be accounted for before changing it.

use std::collections::HashMap;

use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

#[derive(Default)]
struct Buffer<'a> {
    allocation: Option<&'a mut Type>,
    accesses: Vec<&'a mut Type>,
    drops: Vec<&'a mut usize>,
}

type Candidates<'a> = HashMap<usize, Buffer<'a>>;

pub(super) fn shrink_private_buffers(func: &mut TFunction) {
    let mut candidates = Candidates::new();
    for (slot, ty) in func.slot_types.iter().enumerate() {
        if matches!(ty, Type::Slice(elem) if **elem == Type::Bool) && Some(slot) != func.result_slot {
            candidates.insert(slot, Buffer::default());
        }
    }
    if candidates.is_empty() {
        return;
    }
    for (_, slot, _) in &func.params {
        candidates.remove(slot);
    }
    scan(&mut func.body, &mut candidates);
    for buffer in candidates.into_values() {
        if let Some(allocation) = buffer.allocation {
            *allocation = Type::U8;
            for elem in buffer.accesses {
                *elem = Type::U8;
            }
            for size in buffer.drops {
                *size = 1;
            }
        }
    }
}

fn scan<'a>(stmts: &'a mut [TStmt], buffers: &mut Candidates<'a>) {
    for stmt in stmts {
        if buffers.is_empty() {
            break;
        }
        match stmt {
            TStmt::StoreLocal {
                slot,
                value: TExpr {
                    kind: TExprKind::MakeSlice { elem_ty, len, arena_slot: None, .. },
                    ..
                },
                ..
            } => {
                if let Some(buf) = buffers.get_mut(slot) {
                    if *elem_ty == Type::Bool && buf.allocation.is_none() {
                        buf.allocation = Some(elem_ty);
                    } else {
                        buffers.remove(slot);
                    }
                }
                inspect(len, buffers);
            }
            TStmt::StoreLocal { slot, value, .. } => {
                buffers.remove(slot);
                inspect(value, buffers);
            }
            TStmt::StoreIndex { base, index, value, elem_ty, is_slice, .. } => {
                if *is_slice && *elem_ty == Type::Bool && matches!(value.kind, TExprKind::BoolLit(_)) {
                    index_base(base, elem_ty, buffers);
                } else {
                    inspect(base, buffers);
                }
                inspect(index, buffers);
                inspect(value, buffers);
            }
            TStmt::StoreField { base, value, .. } => {
                inspect(base, buffers);
                inspect(value, buffers);
            }
            TStmt::Expr(e) | TStmt::Prove { cond: e, .. } | TStmt::Assert { cond: e, .. } => {
                inspect(e, buffers);
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                inspect(cond, buffers);
                scan(then_body, buffers);
                if let Some(other) = else_body {
                    scan(other, buffers);
                }
            }
            TStmt::While { cond, body, invariants, .. } => {
                inspect(cond, buffers);
                for inv in invariants {
                    inspect(&mut inv.expr, buffers);
                }
                scan(body, buffers);
            }
            TStmt::For { init, cond, step, body, invariants, .. } => {
                for stmt in [init, step].into_iter().flatten() {
                    scan(std::slice::from_mut(stmt.as_mut()), buffers);
                }
                if let Some(c) = cond {
                    inspect(c, buffers);
                }
                for inv in invariants {
                    inspect(&mut inv.expr, buffers);
                }
                scan(body, buffers);
            }
            TStmt::Return { value, runtime_ensures, .. } => {
                if let Some(v) = value {
                    inspect(v, buffers);
                }
                for ens in runtime_ensures {
                    inspect(&mut ens.expr, buffers);
                }
            }
            TStmt::Block(body) | TStmt::Arena { body, .. } => scan(body, buffers),
            TStmt::Defer { stmt, .. } => scan(std::slice::from_mut(stmt.as_mut()), buffers),
            TStmt::DropSlice { slot, elem_size, .. } => {
                if let Some(buf) = buffers.get_mut(slot) {
                    buf.drops.push(elem_size);
                }
            }
            TStmt::DropPtr { slot, .. } => {
                buffers.remove(slot);
            }
            TStmt::StateMachine { .. } => buffers.clear(),
            TStmt::Break | TStmt::Continue | TStmt::ArenaDestroy { .. } => {}
        }
    }
}

fn index_base<'a>(base: &'a mut TExpr, width: &'a mut Type, buffers: &mut Candidates<'a>) {
    if let TExprKind::LoadLocal(slot) = base.kind {
        if let Some(buf) = buffers.get_mut(&slot) {
            buf.accesses.push(width);
        }
    } else {
        inspect(base, buffers);
    }
}

fn inspect<'a>(expr: &'a mut TExpr, buffers: &mut Candidates<'a>) {
    match &mut expr.kind {
        // Any reference outside a direct index or length operation escapes,
        // including a copy to another local, .ptr, a call argument or a return.
        TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => {
            buffers.remove(slot);
        }
        TExprKind::IndexLoad { base, index, elem_ty, is_slice, .. } => {
            if *is_slice && *elem_ty == Type::Bool {
                index_base(base, elem_ty, buffers);
            } else {
                inspect(base, buffers);
            }
            inspect(index, buffers);
        }
        TExprKind::SliceLen { slice } if matches!(slice.kind, TExprKind::LoadLocal(_)) => {}
        TExprKind::Unary { expr, .. } | TExprKind::Cast { expr, .. }
        | TExprKind::BuiltinFree { ptr_expr: expr, .. } | TExprKind::FieldLoad { base: expr, .. }
        | TExprKind::SliceLen { slice: expr } | TExprKind::SlicePtr { slice: expr }
        | TExprKind::StrLen { expr } | TExprKind::NewArray { len: expr, .. }
        | TExprKind::MakeSlice { len: expr, .. } => inspect(expr, buffers),
        TExprKind::Binary { lhs, rhs, .. } => {
            inspect(lhs, buffers);
            inspect(rhs, buffers);
        }
        TExprKind::Call { args, runtime_requires, .. } => {
            for (req, _) in runtime_requires {
                inspect(req, buffers);
            }
            for arg in args {
                inspect(arg, buffers);
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            inspect(callee, buffers);
            for arg in args {
                inspect(arg, buffers);
            }
        }
        TExprKind::BuiltinPrint { args, .. } | TExprKind::StrBuild { parts: args, .. }
        | TExprKind::ArrayLit { elems: args, .. } => {
            for arg in args {
                inspect(arg, buffers);
            }
        }
        TExprKind::NewStruct { field_inits, .. } => {
            for (_, _, init) in field_inits {
                inspect(init, buffers);
            }
        }
        TExprKind::IntLit(_) | TExprKind::FloatLit(_) | TExprKind::BoolLit(_)
        | TExprKind::NullLit | TExprKind::StrLit(_) | TExprKind::EncodedInt(_)
        | TExprKind::EncryptedStr { .. } | TExprKind::FuncRef { .. } => {}
    }
}
