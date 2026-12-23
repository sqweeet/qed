use crate::opt::regalloc::expr_is_leaf;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type};

use super::Codegen;

impl Codegen {
    /// The caller consumes both registers immediately, before emitting other expressions.
    pub(super) fn emit_float_operands(
        &mut self,
        lhs: &TExpr,
        rhs: &TExpr,
        slot_types: &[Type],
    ) -> (String, String) {
        if self.is_simple_flt_expr(rhs) {
            let left = if matches!(lhs.kind, TExprKind::LoadLocal(_) | TExprKind::FloatLit(_))
                || self.has_loop_product(lhs)
            {
                self.resolve_simple_flt(lhs, "d0").unwrap()
            } else {
                self.emit_expr(lhs, slot_types);
                "d0".into()
            };
            let right = self.resolve_simple_flt(rhs, "d1").unwrap();
            return (left, right);
        }

        // A local or literal is unchanged by evaluating the RHS, even across a call.
        if matches!(lhs.kind, TExprKind::LoadLocal(_) | TExprKind::FloatLit(_)) {
            self.emit_expr(rhs, slot_types);
            let left = self.resolve_simple_flt(lhs, "d1").unwrap();
            return (left, "d0".into());
        }

        self.emit_expr(lhs, slot_types);
        self.preserve_float_lhs(rhs, slot_types)
    }

    pub(super) fn preserve_float_lhs(
        &mut self,
        rhs: &TExpr,
        slot_types: &[Type],
    ) -> (String, String) {
        // d2 is volatile and never assigned to locals. Incoming arguments are
        // already saved, but calls and nested scratch users must not clobber it.
        if self.opt_enabled && !self.float_scratch_busy && expr_is_leaf(rhs) {
            self.ins("fmov d2, d0");
            self.float_scratch_busy = true;
            self.emit_expr(rhs, slot_types);
            self.float_scratch_busy = false;
            return ("d2".into(), "d0".into());
        }

        self.ins("str d0, [sp, #-16]!");
        self.emit_expr(rhs, slot_types);
        self.ins("ldr d1, [sp], #16");
        ("d1".into(), "d0".into())
    }

    pub(super) fn emit_float_op(&mut self, op: BinOp, lreg: &str, rreg: &str) {
        match op {
            BinOp::Add => self.ins(&format!("fadd d0, {}, {}", lreg, rreg)),
            BinOp::Sub => self.ins(&format!("fsub d0, {}, {}", lreg, rreg)),
            BinOp::Mul => self.ins(&format!("fmul d0, {}, {}", lreg, rreg)),
            BinOp::Div => self.ins(&format!("fdiv d0, {}, {}", lreg, rreg)),
            BinOp::Eq => {
                self.ins(&format!("fcmp {}, {}", lreg, rreg));
                self.ins("cset x0, eq");
            }
            BinOp::Neq => {
                self.ins(&format!("fcmp {}, {}", lreg, rreg));
                self.ins("cset x0, ne");
            }
            BinOp::Lt => {
                self.ins(&format!("fcmp {}, {}", lreg, rreg));
                self.ins("cset x0, mi");
            }
            BinOp::Lte => {
                self.ins(&format!("fcmp {}, {}", lreg, rreg));
                self.ins("cset x0, ls");
            }
            BinOp::Gt => {
                self.ins(&format!("fcmp {}, {}", lreg, rreg));
                self.ins("cset x0, gt");
            }
            BinOp::Gte => {
                self.ins(&format!("fcmp {}, {}", lreg, rreg));
                self.ins("cset x0, ge");
            }
            _ => unreachable!(),
        }
    }

    pub(super) fn is_simple_flt_expr(&self, expr: &TExpr) -> bool {
        self.can_resolve_simple_flt(expr)
    }
}
