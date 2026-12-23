//! Vector prefixes for counted loops. The ordinary rotated loop remains in
//! place as the fallback for short inputs and the tail for incomplete blocks.
use std::collections::HashSet;

use crate::opt::fold::collect_written_slots;
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::Codegen;

pub(super) struct VectorLoop<'a> {
    slot: usize,
    index: &'static str,
    limit: &'a TExpr,
    scalar: &'a str,
}

impl Codegen {
    /// Called after the initial condition succeeds, before the scalar body
    /// label. Both kernels require a proven in-bounds read of slice[i].
    pub(super) fn emit_vector_prefix(
        &mut self,
        cond: &TExpr,
        body: &[TStmt],
        step: &TStmt,
        scalar: &str,
        end: &str,
        slot_types: &[Type],
    ) {
        if body.is_empty() || body.len() > 2 {
            return;
        }
        let TExprKind::Binary { op: BinOp::Lt, lhs, rhs, .. } = &cond.kind else { return };
        let TExprKind::LoadLocal(i) = lhs.kind else { return };
        let Some(index) = self.cur_plan.reg_of(i) else { return };
        let TStmt::StoreLocal { slot, value, .. } = step else { return };
        let TExprKind::Binary { op: BinOp::Add, lhs: from, rhs: by, .. } = &value.kind
        else { return };
        if lhs.ty != Type::Int || *slot != i
            || !matches!(from.kind, TExprKind::LoadLocal(s) if s == i)
            || !matches!(by.kind, TExprKind::IntLit(1))
        {
            return;
        }
        let bound = match &rhs.kind {
            TExprKind::IntLit(_) => None,
            TExprKind::LoadLocal(s) => Some(*s),
            TExprKind::SliceLen { slice } => match slice.kind {
                TExprKind::LoadLocal(s) => Some(s),
                _ => return,
            },
            _ => return,
        };
        let mut writes = HashSet::new();
        collect_written_slots(body, &mut writes);
        if writes.contains(&i) || bound.is_some_and(|s| i == s || writes.contains(&s)) {
            return;
        }

        let range = VectorLoop { slot: i, index, limit: rhs, scalar };
        if self.try_emit_byte_scan(body, &range) || self.try_emit_reduction(body, &range) {
            // No scalar iteration is needed when the vector prefix was exact.
            self.emit_branch_if_false(cond, end, slot_types);
        }
    }

    /// The only memory access allowed per iteration is a proven slice[i].
    /// On success x16 counts complete blocks, x17 addresses the first one,
    /// and the user-visible index has advanced to the start of the tail.
    pub(super) fn begin_vector(
        &mut self,
        range: &VectorLoop<'_>,
        load: &TExpr,
        element: Type,
        block_elements: u32,
    ) -> bool {
        let TExprKind::IndexLoad {
            base, index, elem_ty, is_slice: true, check_bounds: false,
        } = &load.kind else { return false };
        let TExprKind::LoadLocal(source) = base.kind else { return false };
        if load.ty != element || *elem_ty != element
            || !matches!(&base.ty, Type::Slice(inner) if **inner == element)
            || !matches!(index.kind, TExprKind::LoadLocal(i) if i == range.slot)
        {
            return false;
        }

        debug_assert!(block_elements.is_power_of_two());
        let shift = block_elements.trailing_zeros();
        let scale = if element == Type::U8 { "" } else { ", lsl #3" };
        let Some(limit) = self.resolve_simple_int(range.limit, "x16", "x11") else { return false };
        let i = range.index;
        self.ins(&format!("sub x16, {limit}, {i}"));
        self.ins(&format!("lsr x16, x16, #{shift}"));
        self.ins(&format!("cbz x16, {}", range.scalar));
        let base = self.cur_plan.reg_of(source).unwrap_or_else(|| {
            self.emit_load_local(source, "x17");
            "x17"
        });
        self.ins(&format!("ldr x17, [{base}]"));
        self.ins(&format!("add x17, x17, {i}{scale}"));
        self.ins(&format!("add {i}, {i}, x16, lsl #{shift}"));
        true
    }
}
