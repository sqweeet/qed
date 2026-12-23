//! NEON prefixes for wrapping integer reductions over contiguous slices.

use crate::sema::ir::{TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::vector::VectorLoop;
use super::Codegen;

impl Codegen {
    /// The caller has checked that the loop steps by one, the upper bound is
    /// invariant, and the first iteration is reachable. Only a single, proven
    /// load and an accumulator update can be reordered across iterations.
    pub(super) fn try_emit_reduction(
        &mut self,
        body: &[TStmt],
        range: &VectorLoop<'_>,
    ) -> bool {
        let [TStmt::StoreLocal { slot, value, .. }] = body else { return false };
        if value.ty != Type::Int {
            return false;
        }
        let TExprKind::Binary { op, lhs, rhs, .. } = &value.kind else { return false };
        let left_acc = matches!(lhs.kind, TExprKind::LoadLocal(s) if s == *slot);
        let right_acc = matches!(rhs.kind, TExprKind::LoadLocal(s) if s == *slot);
        let (term, combine) = match op {
            BinOp::Add if left_acc => (rhs, "add"),
            BinOp::Add if right_acc => (lhs, "add"),
            BinOp::Sub if left_acc => (rhs, "sub"),
            _ => return false,
        };
        let (load, element) = match &term.kind {
            TExprKind::Cast { expr, from_ty: Type::U8, to_ty: Type::Int } => (expr, Type::U8),
            _ => (term, Type::Int),
        };
        let Some(acc) = self.cur_plan.reg_of(*slot) else { return false };
        // Load a pair of Q registers per block.
        let bytes = element == Type::U8;
        if !self.begin_vector(range, load, element, if bytes { 32 } else { 4 }) {
            return false;
        }
        let label = self.next_label("reduce");
        self.ins("movi v0.2d, #0");
        self.line(&format!("{label}:"));
        self.ins("ldp q1, q2, [x17], #32");
        if bytes {
            // Widen before summing. The short-lived lanes hold at most
            // 4 * 255 and 8 * 255. Only 64-bit lanes accumulate across loads.
            self.ins("uaddlp v1.8h, v1.16b");
            self.ins("uadalp v1.8h, v2.16b");
            self.ins("uaddlp v1.4s, v1.8h");
            self.ins("uadalp v0.2d, v1.4s");
        } else {
            self.ins("add v1.2d, v1.2d, v2.2d");
            self.ins("add v0.2d, v0.2d, v1.2d");
        }
        self.ins("subs x16, x16, #1");
        self.ins(&format!("b.ne {label}"));
        self.ins("addp d0, v0.2d");
        self.ins("fmov x9, d0");
        self.ins(&format!("{combine} {acc}, {acc}, x9"));
        true
    }
}
