use crate::opt::regalloc::{expr_is_leaf, stmt_is_leaf};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::Codegen;

impl Codegen {
    fn emit_cond_branch(
        &mut self,
        cond: &TExpr,
        target_lbl: &str,
        branch_if_true: bool,
        slot_types: &[Type],
    ) {
        if let TExprKind::Unary {
            op: crate::syntax::ast::UnaryOp::Not,
            expr: inner,
        } = &cond.kind
        {
            self.emit_cond_branch(inner, target_lbl, !branch_if_true, slot_types);
            return;
        }

        if let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind {
            if self.opt_enabled && matches!(op, BinOp::And | BinOp::Or) {
                // OR stops on true, AND stops on false. When that result means
                // fallthrough, jump past the RHS instead of to the outer target.
                let stop = *op == BinOp::Or;
                if stop == branch_if_true {
                    self.emit_cond_branch(lhs, target_lbl, stop, slot_types);
                    self.emit_cond_branch(rhs, target_lbl, stop, slot_types);
                } else {
                    let skip = self.next_label("cond_skip");
                    self.emit_cond_branch(lhs, &skip, stop, slot_types);
                    self.emit_cond_branch(rhs, target_lbl, branch_if_true, slot_types);
                    self.line(&format!("{}:", skip));
                }
                return;
            }
            if matches!(
                lhs.ty,
                Type::Int
                    | Type::U8
                    | Type::Bool
                    | Type::Enum(_, _)
                    | Type::Ptr
                    | Type::Pointer(_)
            ) {
                let cc = match (op, branch_if_true) {
                    (BinOp::Eq, true) | (BinOp::Neq, false) => Some("eq"),
                    (BinOp::Neq, true) | (BinOp::Eq, false) => Some("ne"),
                    (BinOp::Lt, true) | (BinOp::Gte, false) => Some("lt"),
                    (BinOp::Lte, true) | (BinOp::Gt, false) => Some("le"),
                    (BinOp::Gt, true) | (BinOp::Lte, false) => Some("gt"),
                    (BinOp::Gte, true) | (BinOp::Lt, false) => Some("ge"),
                    _ => None,
                };
                if let Some(cc) = cc {
                    if let TExprKind::IntLit(0) = rhs.kind {
                        if cc == "eq" || cc == "ne" {
                            let lreg = if let Some(r) = self.resolve_int_atom(lhs, "x0") {
                                r
                            } else {
                                self.emit_expr(lhs, slot_types);
                                "x0".to_string()
                            };
                            let op_str = if cc == "eq" { "cbz" } else { "cbnz" };
                            self.ins(&format!("{} {}, {}", op_str, lreg, target_lbl));
                            return;
                        }
                    }
                    if let TExprKind::IntLit(imm) = rhs.kind {
                        if (0..=4095).contains(&imm) {
                            let lreg = if let Some(r) = self.resolve_int_atom(lhs, "x0") {
                                r
                            } else {
                                self.emit_expr(lhs, slot_types);
                                "x0".to_string()
                            };
                            self.ins(&format!("cmp {}, #{}", lreg, imm));
                            self.ins(&format!("b.{} {}", cc, target_lbl));
                            return;
                        }
                    }
                    if Self::is_simple_int_atom(rhs) {
                        let lreg = if let Some(r) = self.resolve_int_atom(lhs, "x0") {
                            r
                        } else {
                            self.emit_expr(lhs, slot_types);
                            "x0".to_string()
                        };
                        let rreg = self.resolve_int_atom(rhs, "x1").unwrap();
                        self.ins(&format!("cmp {}, {}", lreg, rreg));
                        self.ins(&format!("b.{} {}", cc, target_lbl));
                        return;
                    }
                }
            } else if lhs.ty == Type::Float {
                let cc = match (op, branch_if_true) {
                    (BinOp::Eq, true) | (BinOp::Neq, false) => Some("eq"),
                    (BinOp::Neq, true) | (BinOp::Eq, false) => Some("ne"),
                    (BinOp::Lt, true) => Some("mi"),
                    (BinOp::Lt, false) => Some("pl"),
                    (BinOp::Lte, true) => Some("ls"),
                    (BinOp::Lte, false) => Some("hi"),
                    (BinOp::Gt, true) => Some("gt"),
                    (BinOp::Gt, false) => Some("le"),
                    (BinOp::Gte, true) => Some("ge"),
                    (BinOp::Gte, false) => Some("lt"),
                    _ => None,
                };
                if let Some(cc) = cc {
                    if self.opt_enabled || self.is_simple_flt_expr(rhs) {
                        let (lreg, rreg) = self.emit_float_operands(lhs, rhs, slot_types);
                        self.ins(&format!("fcmp {}, {}", lreg, rreg));
                        self.ins(&format!("b.{} {}", cc, target_lbl));
                        return;
                    }
                }
            }
        }

        if let TExprKind::LoadLocal(slot) = cond.kind {
            if let Some(r) = self.cur_plan.reg_of(slot) {
                let op_str = if branch_if_true { "cbnz" } else { "cbz" };
                self.ins(&format!("{} {}, {}", op_str, r, target_lbl));
                return;
            }
        }

        self.emit_expr(cond, slot_types);
        let op_str = if branch_if_true { "cbnz" } else { "cbz" };
        self.ins(&format!("{} x0, {}", op_str, target_lbl));
    }

    /// Fast conditional branch if false.
    pub(super) fn emit_branch_if_false(
        &mut self,
        cond: &TExpr,
        false_lbl: &str,
        slot_types: &[Type],
    ) {
        self.emit_cond_branch(cond, false_lbl, false, slot_types);
    }

    pub(super) fn emit_branch_if_true(
        &mut self,
        cond: &TExpr,
        true_lbl: &str,
        slot_types: &[Type],
    ) {
        self.emit_cond_branch(cond, true_lbl, true, slot_types);
    }

    fn is_small_rotatable_cond(&self, cond: &TExpr) -> bool {
        // Rotation emits the condition twice. Bound the whole expression,
        // including chains of comparisons and floating-point arithmetic.
        let mut budget = 16;
        self.fits_rotation_budget(cond, &mut budget) && expr_is_leaf(cond)
    }

    fn fits_rotation_budget(&self, expr: &TExpr, budget: &mut usize) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match &expr.kind {
            TExprKind::Unary { expr, .. } | TExprKind::Cast { expr, .. } => {
                self.fits_rotation_budget(expr, budget)
            }
            TExprKind::Binary { lhs, rhs, .. } => {
                self.fits_rotation_budget(lhs, budget) && self.fits_rotation_budget(rhs, budget)
            }
            _ => self.is_simple_int_expr(expr) || self.is_simple_flt_expr(expr),
        }
    }

    fn try_emit_fast_store_local(&mut self, slot: usize, value: &TExpr, slot_types: &[Type]) -> bool {
        let Some(dst) = self.cur_plan.reg_of(slot) else {
            return false;
        };
        if value.ty == Type::Float {
            match &value.kind {
                TExprKind::FloatLit(v) => {
                    self.emit_load_flt_imm(dst, *v);
                    return true;
                }
                TExprKind::LoadLocal(src) => {
                    self.emit_load_local(*src, dst);
                    return true;
                }
                TExprKind::Binary { op, lhs, rhs, .. }
                    if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) =>
                {
                    if matches!(lhs.kind, TExprKind::LoadLocal(s) if s == slot) {
                        let mnem = match op {
                            BinOp::Add => "fadd",
                            BinOp::Sub => "fsub",
                            BinOp::Mul => "fmul",
                            BinOp::Div => "fdiv",
                            _ => unreachable!(),
                        };
                        if let Some(rreg) = self.resolve_simple_flt(rhs, "d1") {
                            self.ins(&format!("{} {}, {}, {}", mnem, dst, dst, rreg));
                            return true;
                        }
                        self.emit_expr(rhs, slot_types);
                        self.ins(&format!("{} {}, {}, d0", mnem, dst, dst));
                        return true;
                    }
                }
                _ => {}
            }
            return false;
        }

        match &value.kind {
            TExprKind::IntLit(v) => {
                self.emit_load_imm(dst, *v);
                return true;
            }
            TExprKind::BoolLit(b) => {
                self.ins(&format!("mov {}, #{}", dst, if *b { 1 } else { 0 }));
                return true;
            }
            TExprKind::NullLit => {
                self.ins(&format!("mov {}, #0", dst));
                return true;
            }
            TExprKind::LoadLocal(src) => {
                self.emit_load_local(*src, dst);
                return true;
            }
            TExprKind::Binary { op, lhs, rhs, .. } if value.ty == Type::Int => {
                if matches!(lhs.kind, TExprKind::LoadLocal(s) if s == slot) {
                    if let TExprKind::IntLit(imm) = rhs.kind {
                        match op {
                            BinOp::Add if (0..=4095).contains(&imm) => {
                                self.ins(&format!("add {}, {}, #{}", dst, dst, imm));
                                return true;
                            }
                            BinOp::Sub if (0..=4095).contains(&imm) => {
                                self.ins(&format!("sub {}, {}, #{}", dst, dst, imm));
                                return true;
                            }
                            BinOp::Shl if (0..64).contains(&imm) => {
                                self.ins(&format!("lsl {}, {}, #{}", dst, dst, imm));
                                return true;
                            }
                            BinOp::Shr if (0..64).contains(&imm) => {
                                self.ins(&format!("asr {}, {}, #{}", dst, dst, imm));
                                return true;
                            }
                            BinOp::BitAnd if Self::is_arm64_bitmask_imm(imm) => {
                                self.ins(&format!("and {}, {}, #{}", dst, dst, imm));
                                return true;
                            }
                            BinOp::BitOr if Self::is_arm64_bitmask_imm(imm) => {
                                self.ins(&format!("orr {}, {}, #{}", dst, dst, imm));
                                return true;
                            }
                            BinOp::BitXor if Self::is_arm64_bitmask_imm(imm) => {
                                self.ins(&format!("eor {}, {}, #{}", dst, dst, imm));
                                return true;
                            }
                            _ => {}
                        }
                    }
                    let mnem = match op {
                        BinOp::Add => Some("add"),
                        BinOp::Sub => Some("sub"),
                        BinOp::Mul => Some("mul"),
                        BinOp::BitAnd => Some("and"),
                        BinOp::BitOr => Some("orr"),
                        BinOp::BitXor => Some("eor"),
                        BinOp::Shl => Some("lsl"),
                        BinOp::Shr => Some("asr"),
                        _ => None,
                    };
                    if let Some(m) = mnem {
                        if let Some(rreg) = self.resolve_simple_int(rhs, "x1", "x2") {
                            self.ins(&format!("{} {}, {}, {}", m, dst, dst, rreg));
                            return true;
                        }
                        self.emit_expr(rhs, slot_types);
                        self.ins(&format!("{} {}, {}, x0", m, dst, dst));
                        return true;
                    }
                }
            }
            _ => {}
        }
        false
    }

    pub(super) fn emit_stmt(&mut self, stmt: &TStmt, slot_types: &[Type]) {
        let enter = self.opt_enabled
            && self.loop_floats.is_none()
            && matches!(stmt, TStmt::While { .. } | TStmt::For { .. })
            && stmt_is_leaf(stmt);
        if enter {
            self.enter_float_loop(stmt);
        }
        self.emit_stmt_inner(stmt, slot_types);
        if enter {
            self.loop_floats = None;
        }
    }

    fn emit_stmt_inner(&mut self, stmt: &TStmt, slot_types: &[Type]) {
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                if slot_types
                    .get(*slot)
                    .map(|t| t.is_value_aggregate(&self.layouts))
                    .unwrap_or(false)
                {
                    let size = slot_types[*slot].size_bytes_with(&self.layouts);
                    self.emit_expr(value, slot_types);
                    self.emit_struct_slot_addr(*slot, "x1");
                    self.emit_copy_bytes("x1", "x0", size);
                    return;
                }
                if self.opt_enabled && self.try_emit_fast_store_local(*slot, value, slot_types) {
                    return;
                }
                self.emit_expr(value, slot_types);
                self.emit_store_local(*slot, if value.ty == Type::Float { "d0" } else { "x0" });
            }
            TStmt::StoreIndex {
                base,
                index,
                elem_ty,
                is_slice,
                check_bounds,
                value,
                ..
            } => {
                if elem_ty.is_value_aggregate(&self.layouts) {
                    let size = elem_ty.size_bytes_with(&self.layouts);
                    let stride = size;
                    self.emit_expr(base, slot_types);
                    self.ins("str x0, [sp, #-16]!");
                    self.emit_expr(index, slot_types);
                    self.ins("str x0, [sp, #-16]!");
                    self.emit_expr(value, slot_types);
                    self.ins("ldr x2, [sp], #16");
                    self.ins("ldr x1, [sp], #16");
                    if *is_slice {
                        if *check_bounds {
                            let ok_lbl = self.next_label("bnd_ok");
                            self.ins("ldr x10, [x1, #8]");
                            self.ins("cmp x2, x10");
                            self.ins(&format!("b.lo {}", ok_lbl));
                            self.emit_trap_with_message("array index out of bounds");
                            self.line(&format!("{}:", ok_lbl));
                        }
                        self.ins("ldr x1, [x1]");
                    }
                    self.emit_load_imm("x10", stride as i64);
                    self.ins("mul x2, x2, x10");
                    self.ins("add x1, x1, x2");
                    self.emit_copy_bytes("x1", "x0", size);
                    return;
                }
                // Fast path 1: Fused compound element update `arr[idx] op= rhs` (computes address ONCE!)
                if self.opt_enabled
                    && !*check_bounds
                    && self.can_resolve_base_and_idx(base, index)
                    && matches!(elem_ty, Type::Float | Type::Int)
                {
                    if let TExprKind::Binary {
                        op,
                        lhs,
                        rhs,
                        check_div_zero: false,
                    } = &value.kind
                    {
                        if let TExprKind::IndexLoad {
                            base: b2,
                            index: i2,
                            is_slice: s2,
                            check_bounds: false,
                            ..
                        } = &lhs.kind
                        {
                            if *s2 == *is_slice
                                && expr_is_leaf(rhs)
                                && exprs_same_simple(base, b2)
                                && exprs_same_simple(index, i2)
                            {
                                if *elem_ty == Type::Float
                                    && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div)
                                {
                                    self.emit_expr(rhs, slot_types);
                                    let breg = self.resolve_simple_base(base, "x1").unwrap();
                                    let base_ptr = if *is_slice {
                                        self.ins(&format!("ldr x1, [{}]", breg));
                                        "x1".to_string()
                                    } else {
                                        breg
                                    };
                                    let mnem = match op {
                                        BinOp::Add => "fadd",
                                        BinOp::Sub => "fsub",
                                        BinOp::Mul => "fmul",
                                        BinOp::Div => "fdiv",
                                        _ => unreachable!(),
                                    };
                                    if let TExprKind::IntLit(k) = index.kind {
                                        if (0..=4095).contains(&k) {
                                            self.ins(&format!("ldr d1, [{}, #{}]", base_ptr, k * 8));
                                            self.ins(&format!("{} d0, d1, d0", mnem));
                                            self.ins(&format!("str d0, [{}, #{}]", base_ptr, k * 8));
                                            return;
                                        }
                                    }
                                    let ireg = self.resolve_simple_int(index, "x2", "x10").unwrap();
                                    self.ins(&format!("ldr d1, [{}, {}, lsl #3]", base_ptr, ireg));
                                    self.ins(&format!("{} d0, d1, d0", mnem));
                                    self.ins(&format!("str d0, [{}, {}, lsl #3]", base_ptr, ireg));
                                    return;
                                }
                                if *elem_ty == Type::Int
                                    && matches!(
                                        op,
                                        BinOp::Add
                                            | BinOp::Sub
                                            | BinOp::Mul
                                            | BinOp::BitAnd
                                            | BinOp::BitOr
                                            | BinOp::BitXor
                                    )
                                {
                                    self.emit_expr(rhs, slot_types);
                                    let breg = self.resolve_simple_base(base, "x1").unwrap();
                                    let base_ptr = if *is_slice {
                                        self.ins(&format!("ldr x1, [{}]", breg));
                                        "x1".to_string()
                                    } else {
                                        breg
                                    };
                                    let mnem = match op {
                                        BinOp::Add => "add",
                                        BinOp::Sub => "sub",
                                        BinOp::Mul => "mul",
                                        BinOp::BitAnd => "and",
                                        BinOp::BitOr => "orr",
                                        BinOp::BitXor => "eor",
                                        _ => unreachable!(),
                                    };
                                    if let TExprKind::IntLit(k) = index.kind {
                                        if (0..=4095).contains(&k) {
                                            self.ins(&format!("ldr x11, [{}, #{}]", base_ptr, k * 8));
                                            self.ins(&format!("{} x0, x11, x0", mnem));
                                            self.ins(&format!("str x0, [{}, #{}]", base_ptr, k * 8));
                                            return;
                                        }
                                    }
                                    let ireg = self.resolve_simple_int(index, "x2", "x10").unwrap();
                                    self.ins(&format!("ldr x11, [{}, {}, lsl #3]", base_ptr, ireg));
                                    self.ins(&format!("{} x0, x11, x0", mnem));
                                    self.ins(&format!("str x0, [{}, {}, lsl #3]", base_ptr, ireg));
                                    return;
                                }
                            }
                        }
                    }
                }

                // Fast path 2: Zero-stack-push indexed store when base & index are simple
                // A call in the RHS can mutate a field used by the index, even
                // if the array itself is a local. Capture that index first.
                let safe_reorder = expr_is_leaf(value)
                    || (matches!(base.kind, TExprKind::LoadLocal(_))
                        && crate::opt::fold::is_local_only_expr(index));
                if self.opt_enabled && safe_reorder && self.can_resolve_base_and_idx(base, index) {
                    self.emit_expr(value, slot_types);
                    let breg = self.resolve_simple_base(base, "x1").unwrap();
                    if *is_slice && *check_bounds {
                        let ireg = self.resolve_simple_int(index, "x2", "x10").unwrap();
                        let ok_lbl = self.next_label("bnd_ok");
                        self.ins(&format!("ldr x10, [{}, #8]", breg));
                        self.ins(&format!("cmp {}, x10", ireg));
                        self.ins(&format!("b.lo {}", ok_lbl));
                        self.emit_trap_with_message("array index out of bounds");
                        self.line(&format!("{}:", ok_lbl));
                        self.ins(&format!("ldr x1, [{}]", breg));
                        if *elem_ty == Type::U8 {
                            self.ins(&format!("strb w0, [x1, {}]", ireg));
                        } else if *elem_ty == Type::Float {
                            self.ins(&format!("str d0, [x1, {}, lsl #3]", ireg));
                        } else {
                            self.ins(&format!("str x0, [x1, {}, lsl #3]", ireg));
                        }
                        return;
                    }
                    let base_ptr = if *is_slice {
                        self.ins(&format!("ldr x1, [{}]", breg));
                        "x1".to_string()
                    } else {
                        breg
                    };
                    if let TExprKind::IntLit(k) = index.kind {
                        if *elem_ty == Type::U8 && (0..=4095).contains(&k) {
                            self.ins(&format!("strb w0, [{}, #{}]", base_ptr, k));
                            return;
                        }
                        if *elem_ty != Type::U8 && (0..=4095).contains(&k) {
                            let s = if *elem_ty == Type::Float { "str d0" } else { "str x0" };
                            self.ins(&format!("{}, [{}, #{}]", s, base_ptr, k * 8));
                            return;
                        }
                    }
                    let ireg = self.resolve_simple_int(index, "x2", "x10").unwrap();
                    if *elem_ty == Type::U8 {
                        self.ins(&format!("strb w0, [{}, {}]", base_ptr, ireg));
                    } else if *elem_ty == Type::Float {
                        self.ins(&format!("str d0, [{}, {}, lsl #3]", base_ptr, ireg));
                    } else {
                        self.ins(&format!("str x0, [{}, {}, lsl #3]", base_ptr, ireg));
                    }
                    return;
                }

                // General fallback
                self.emit_expr(base, slot_types);
                self.ins("str x0, [sp, #-16]!");
                self.emit_expr(index, slot_types);
                self.ins("str x0, [sp, #-16]!");
                self.emit_expr(value, slot_types);
                self.ins("ldr x2, [sp], #16");
                self.ins("ldr x1, [sp], #16");
                if *is_slice {
                    if *check_bounds {
                        let ok_lbl = self.next_label("bnd_ok");
                        self.ins("ldr x10, [x1, #8]");
                        self.ins("cmp x2, x10");
                        self.ins(&format!("b.lo {}", ok_lbl));
                        self.emit_trap_with_message("array index out of bounds");
                        self.line(&format!("{}:", ok_lbl));
                    }
                    self.ins("ldr x1, [x1]");
                }
                if *elem_ty == Type::U8 {
                    self.ins("strb w0, [x1, x2]");
                } else if *elem_ty == Type::Float {
                    self.ins("str d0, [x1, x2, lsl #3]");
                } else {
                    self.ins("str x0, [x1, x2, lsl #3]");
                }
            }
            TStmt::StoreField {
                base,
                offset,
                field_ty,
                value,
                ..
            } => {
                if field_ty.is_value_aggregate(&self.layouts) {
                    let size = field_ty.size_bytes_with(&self.layouts);
                    self.emit_expr(base, slot_types);
                    self.ins("str x0, [sp, #-16]!");
                    self.emit_expr(value, slot_types);
                    self.ins("ldr x1, [sp], #16");
                    if *offset > 0 {
                        self.emit_load_imm("x10", *offset as i64);
                        self.ins("add x1, x1, x10");
                    }
                    self.emit_copy_bytes("x1", "x0", size);
                    return;
                }
                if self.opt_enabled
                    && !base.ty.is_value_aggregate(&self.layouts)
                    && matches!(base.kind, TExprKind::LoadLocal(_))
                {
                    self.emit_expr(value, slot_types);
                    let breg = self.resolve_int_atom(base, "x9").unwrap();
                    let reg = if *field_ty == Type::Float { "d0" } else { "x0" };
                    if *offset % 8 == 0 && *offset <= 32760 {
                        self.ins(&format!("str {}, [{}, #{}]", reg, breg, offset));
                    } else {
                        self.emit_load_imm("x10", *offset as i64);
                        self.ins(&format!("add x9, {}, x10", breg));
                        self.ins(&format!("str {}, [x9]", reg));
                    }
                    return;
                }
                self.emit_expr(base, slot_types);
                self.ins("str x0, [sp, #-16]!");
                self.emit_expr(value, slot_types);
                self.ins("ldr x9, [sp], #16");
                let reg = if *field_ty == Type::Float { "d0" } else { "x0" };
                if *offset % 8 == 0 && *offset <= 32760 {
                    self.ins(&format!("str {}, [x9, #{}]", reg, offset));
                } else {
                    self.emit_load_imm("x10", *offset as i64);
                    self.ins("add x9, x9, x10");
                    self.ins(&format!("str {}, [x9]", reg));
                }
            }
            TStmt::Expr(expr) => self.emit_expr(expr, slot_types),
            TStmt::Block(stmts) => {
                self.emit_stmts(stmts, slot_types);
            }
            TStmt::Prove {
                cond,
                raw_text,
                runtime_failure,
                emit_runtime_check,
                ..
            } => {
                if *emit_runtime_check {
                    let ok_lbl = self.next_label("prove_ok");
                    self.emit_branch_if_true(cond, &ok_lbl, slot_types);
                    if let Some(msg) = runtime_failure {
                        self.emit_trap_with_message(msg);
                    } else {
                        self.emit_trap_with_message(&format!("prove({}) failed at runtime", raw_text));
                    }
                    self.line(&format!("{}:", ok_lbl));
                }
            }
            TStmt::Assert {
                cond,
                message,
                location,
                ..
            } => {
                let ok_lbl = self.next_label("assert_ok");
                self.emit_branch_if_true(cond, &ok_lbl, slot_types);
                self.emit_print_cstr_literal(&format!(
                    "ASSERTION FAILED ({}): {}\n",
                    location, message
                ));
                self.ins("mov x0, #1");
                self.ins("bl _exit");
                self.line(&format!("{}:", ok_lbl));
            }
            TStmt::Return {
                value,
                runtime_ensures,
                ..
            } => {
                if self.current_return_type.is_value_aggregate(&self.layouts) {
                    if let Some(expr) = value {
                        self.emit_expr(expr, slot_types);
                        if let Some(rel) = self.cur_hidden_ret_rel {
                            let off = self.cur_extra_base + rel as i64;
                            self.emit_frame_addr("x1", off);
                            self.ins("ldr x1, [x1]");
                            let size = self.current_return_type.size_bytes_with(&self.layouts);
                            self.emit_copy_bytes("x1", "x0", size);
                        }
                    }
                    for ens in runtime_ensures {
                        let ok_lbl = self.next_label("ens_ok");
                        self.emit_branch_if_true(&ens.expr, &ok_lbl, slot_types);
                        self.emit_trap_with_message(&format!(
                            "postcondition '{}' failed",
                            ens.raw_text
                        ));
                        self.line(&format!("{}:", ok_lbl));
                    }
                    if self.cur_leaf_no_frame {
                        self.ins("ret");
                    } else {
                        let ret = self.current_ret_label.clone();
                        self.ins(&format!("b {}", ret));
                    }
                    return;
                }
                if let Some(expr) = value {
                    self.emit_expr(expr, slot_types);
                    if !runtime_ensures.is_empty() {
                        if let Some(rslot) = self.current_result_slot {
                            let reg = if self.current_return_type == Type::Float {
                                "d0"
                            } else {
                                "x0"
                            };
                            self.emit_store_local(rslot, reg);
                            for ens in runtime_ensures {
                                let ok_lbl = self.next_label("ens_ok");
                                self.emit_branch_if_true(&ens.expr, &ok_lbl, slot_types);
                                self.emit_trap_with_message(&format!(
                                    "postcondition '{}' failed",
                                    ens.raw_text
                                ));
                                self.line(&format!("{}:", ok_lbl));
                            }
                            self.emit_load_local(rslot, reg);
                        }
                    }
                } else {
                    for ens in runtime_ensures {
                        let ok_lbl = self.next_label("ens_ok");
                        self.emit_branch_if_true(&ens.expr, &ok_lbl, slot_types);
                        self.emit_trap_with_message(&format!(
                            "postcondition '{}' failed",
                            ens.raw_text
                        ));
                        self.line(&format!("{}:", ok_lbl));
                    }
                    self.ins("mov x0, #0");
                }
                if self.cur_leaf_no_frame {
                    self.ins("ret");
                } else {
                    let ret = self.current_ret_label.clone();
                    self.ins(&format!("b {}", ret));
                }
            }
            TStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if self.opt_enabled {
                    if !self.loop_stack.is_empty() && self.try_emit_counter_if(stmt).is_some() {
                        return;
                    }
                    if let Some(else_stmts) = else_body {
                        if self.try_emit_branchless_if(cond, then_body, else_stmts, slot_types) {
                            return;
                        }
                    }
                }
                if let Some(else_stmts) = else_body {
                    let else_lbl = self.next_label("else");
                    let end_lbl = self.next_label("endif");
                    self.emit_branch_if_false(cond, &else_lbl, slot_types);
                    self.emit_stmts(then_body, slot_types);
                    let then_term = matches!(
                        then_body.last(),
                        Some(TStmt::Return { .. } | TStmt::Break | TStmt::Continue)
                    );
                    if !then_term {
                        self.ins(&format!("b {}", end_lbl));
                    }
                    self.line(&format!("{}:", else_lbl));
                    self.emit_stmts(else_stmts, slot_types);
                    self.line(&format!("{}:", end_lbl));
                } else {
                    let end_lbl = self.next_label("endif");
                    self.emit_branch_if_false(cond, &end_lbl, slot_types);
                    self.emit_stmts(then_body, slot_types);
                    self.line(&format!("{}:", end_lbl));
                }
            }
            TStmt::While {
                cond,
                invariants,
                body,
                ..
            } => {
                let has_rt_inv = invariants.iter().any(|i| i.runtime_check);

                // Special fast case: `while true { ...; if break_cond { break; } }` -> bottom-tested do-while!
                if self.opt_enabled
                    && !has_rt_inv
                    && matches!(cond.kind, TExprKind::BoolLit(true))
                {
                    if let Some(TStmt::If {
                        cond: break_cond,
                        then_body,
                        else_body: None,
                        ..
                    }) = body.last()
                    {
                        if then_body.len() == 1 && matches!(then_body[0], TStmt::Break) {
                            let start_lbl = self.next_label("while_start");
                            let end_lbl = self.next_label("while_end");
                            self.line(&format!("{}:", start_lbl));
                            self.loop_stack.push((start_lbl.clone(), end_lbl.clone()));
                            self.emit_stmts(&body[..body.len() - 1], slot_types);
                            self.loop_stack.pop();
                            self.emit_branch_if_false(break_cond, &start_lbl, slot_types);
                            self.line(&format!("{}:", end_lbl));
                            return;
                        }
                    }
                    // Plain `while true` (no redundant `mov x0, #1; cbz x0`!)
                    let start_lbl = self.next_label("while_start");
                    let end_lbl = self.next_label("while_end");
                    self.line(&format!("{}:", start_lbl));
                    self.loop_stack.push((start_lbl.clone(), end_lbl.clone()));
                    self.emit_stmts(body, slot_types);
                    self.loop_stack.pop();
                    let body_term = matches!(
                        body.last(),
                        Some(TStmt::Return { .. } | TStmt::Break | TStmt::Continue)
                    );
                    if !body_term {
                        self.ins(&format!("b {}", start_lbl));
                    }
                    self.line(&format!("{}:", end_lbl));
                    return;
                }

                // Bottom-tested loop rotation (1 branch per iteration instead of 2!)
                if self.opt_enabled && !has_rt_inv && self.is_small_rotatable_cond(cond) {
                    let body_lbl = self.next_label("while_body");
                    let cond_lbl = self.next_label("while_cond");
                    let end_lbl = self.next_label("while_end");
                    self.emit_branch_if_false(cond, &end_lbl, slot_types);
                    if let Some((step, prefix)) = body.split_last() {
                        self.emit_vector_prefix(cond, prefix, step, &body_lbl, &end_lbl, slot_types);
                    }
                    self.line(&format!("{}:", body_lbl));
                    self.loop_stack.push((cond_lbl.clone(), end_lbl.clone()));
                    self.emit_stmts(body, slot_types);
                    self.loop_stack.pop();
                    self.line(&format!("{}:", cond_lbl));
                    self.emit_branch_if_true(cond, &body_lbl, slot_types);
                    self.line(&format!("{}:", end_lbl));
                    return;
                }

                let start_lbl = self.next_label("while_start");
                let end_lbl = self.next_label("while_end");
                self.line(&format!("{}:", start_lbl));
                for inv in invariants {
                    if inv.runtime_check {
                        let ok_lbl = self.next_label("inv_ok");
                        self.emit_branch_if_true(&inv.expr, &ok_lbl, slot_types);
                        self.emit_trap_with_message(&format!(
                            "loop invariant '{}' failed",
                            inv.raw_text
                        ));
                        self.line(&format!("{}:", ok_lbl));
                    }
                }
                self.emit_branch_if_false(cond, &end_lbl, slot_types);
                self.loop_stack.push((start_lbl.clone(), end_lbl.clone()));
                self.emit_stmts(body, slot_types);
                self.loop_stack.pop();
                self.ins(&format!("b {}", start_lbl));
                self.line(&format!("{}:", end_lbl));
            }
            TStmt::For {
                init,
                cond,
                step,
                invariants,
                body,
                ..
            } => {
                if let Some(init_stmt) = init {
                    self.emit_stmt(init_stmt, slot_types);
                }
                let has_rt_inv = invariants.iter().any(|i| i.runtime_check);

                // Bottom-tested rotated `for` loop (1 branch per iteration!)
                if self.opt_enabled && !has_rt_inv {
                    if let Some(c) = cond {
                        if self.is_small_rotatable_cond(c) {
                            let body_lbl = self.next_label("for_body");
                            let step_lbl = self.next_label("for_step");
                            let end_lbl = self.next_label("for_end");
                            self.emit_branch_if_false(c, &end_lbl, slot_types);
                            if let Some(step) = step.as_deref() {
                                self.emit_vector_prefix(c, body, step, &body_lbl, &end_lbl, slot_types);
                            }
                            self.line(&format!("{}:", body_lbl));
                            self.loop_stack.push((step_lbl.clone(), end_lbl.clone()));
                            self.emit_stmts(body, slot_types);
                            self.loop_stack.pop();
                            self.line(&format!("{}:", step_lbl));
                            if let Some(step_stmt) = step {
                                self.emit_stmt(step_stmt, slot_types);
                            }
                            self.emit_branch_if_true(c, &body_lbl, slot_types);
                            self.line(&format!("{}:", end_lbl));
                            return;
                        }
                    }
                }

                let cond_lbl = self.next_label("for_cond");
                let step_lbl = self.next_label("for_step");
                let end_lbl = self.next_label("for_end");

                self.line(&format!("{}:", cond_lbl));
                for inv in invariants {
                    if inv.runtime_check {
                        let ok_lbl = self.next_label("inv_ok");
                        self.emit_branch_if_true(&inv.expr, &ok_lbl, slot_types);
                        self.emit_trap_with_message(&format!(
                            "loop invariant '{}' failed",
                            inv.raw_text
                        ));
                        self.line(&format!("{}:", ok_lbl));
                    }
                }
                if let Some(c) = cond {
                    self.emit_branch_if_false(c, &end_lbl, slot_types);
                }
                self.loop_stack.push((step_lbl.clone(), end_lbl.clone()));
                self.emit_stmts(body, slot_types);
                self.loop_stack.pop();

                self.line(&format!("{}:", step_lbl));
                if let Some(step_stmt) = step {
                    self.emit_stmt(step_stmt, slot_types);
                }
                self.ins(&format!("b {}", cond_lbl));
                self.line(&format!("{}:", end_lbl));
            }
            TStmt::Break => {
                let (_, break_lbl) = self.loop_stack.last().expect("break outside loop").clone();
                self.ins(&format!("b {}", break_lbl));
            }
            TStmt::Continue => {
                let (cont_lbl, _) = self
                    .loop_stack
                    .last()
                    .expect("continue outside loop")
                    .clone();
                self.ins(&format!("b {}", cont_lbl));
            }
            TStmt::ArenaDestroy {
                arena_slot,
                zeroize,
            } => {
                self.emit_arena_destroy(*arena_slot, *zeroize);
            }
            TStmt::DropPtr { slot, zero_bytes } => {
                self.emit_drop_ptr(*slot, *zero_bytes);
            }
            TStmt::DropSlice {
                slot,
                elem_size,
                zeroize,
            } => {
                self.emit_drop_slice(*slot, *elem_size, *zeroize);
            }
            TStmt::Defer { .. } | TStmt::Arena { .. } => {
                unreachable!("Defer/Arena must be lowered by memory pass before codegen")
            }
            TStmt::StateMachine {
                state_slot,
                entry_id,
                exit_id,
                xor_key,
                blocks,
            } => {
                self.emit_state_machine(
                    *state_slot,
                    *entry_id,
                    *exit_id,
                    *xor_key,
                    blocks,
                    slot_types,
                );
            }
        }
    }

    fn simple_cmp_cc(cond: &TExpr) -> Option<(&TExpr, &TExpr, &'static str)> {
        let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind else {
            return None;
        };
        if !matches!(
            lhs.ty,
            Type::Int | Type::U8 | Type::Bool | Type::Enum(_, _) | Type::Ptr | Type::Pointer(_)
        ) {
            return None;
        }
        if !Self::is_simple_int_atom(lhs) || !Self::is_simple_int_atom(rhs) {
            return None;
        }
        let cc = match op {
            BinOp::Eq => "eq",
            BinOp::Neq => "ne",
            BinOp::Lt => "lt",
            BinOp::Lte => "le",
            BinOp::Gt => "gt",
            BinOp::Gte => "ge",
            _ => return None,
        };
        Some((lhs, rhs, cc))
    }

    fn can_emit_branchless_if(
        cond: &TExpr,
        then_body: &[TStmt],
        else_body: &[TStmt],
        expected_slot: Option<usize>,
    ) -> Option<usize> {
        let (lhs, rhs, _) = Self::simple_cmp_cc(cond)?;
        if then_body.len() != 1 || else_body.len() != 1 {
            return None;
        }
        let TStmt::StoreLocal {
            slot: dst_slot,
            value: then_val,
            ..
        } = &then_body[0]
        else {
            return None;
        };
        if let Some(exp) = expected_slot {
            if *dst_slot != exp {
                return None;
            }
        }
        if then_val.ty == Type::Float || !Self::is_simple_int_atom(then_val) {
            return None;
        }
        match &else_body[0] {
            TStmt::StoreLocal {
                slot: s2,
                value: else_val,
                ..
            } if *s2 == *dst_slot
                && else_val.ty != Type::Float
                && Self::is_simple_int_atom(else_val) =>
            {
                Some(*dst_slot)
            }
            TStmt::If {
                cond: c2,
                then_body: tb2,
                else_body: Some(eb2),
                ..
            } => {
                // Nested else-if writes dst_slot first, so outer cond & then_val must not read dst_slot
                let reads_dst = |e: &TExpr| matches!(e.kind, TExprKind::LoadLocal(s) if s == *dst_slot);
                if reads_dst(lhs) || reads_dst(rhs) || reads_dst(then_val) {
                    return None;
                }
                Self::can_emit_branchless_if(c2, tb2, eb2, Some(*dst_slot))
            }
            _ => None,
        }
    }

    fn try_emit_branchless_if(
        &mut self,
        cond: &TExpr,
        then_body: &[TStmt],
        else_body: &[TStmt],
        slot_types: &[Type],
    ) -> bool {
        let Some(dst_slot) = Self::can_emit_branchless_if(cond, then_body, else_body, None) else {
            return false;
        };
        if slot_types
            .get(dst_slot)
            .map(|t| t.is_value_aggregate(&self.layouts))
            .unwrap_or(false)
        {
            return false;
        }
        self.emit_branchless_if_unchecked(cond, then_body, else_body, dst_slot);
        true
    }

    fn emit_branchless_if_unchecked(
        &mut self,
        cond: &TExpr,
        then_body: &[TStmt],
        else_body: &[TStmt],
        dst_slot: usize,
    ) {
        let (lhs, rhs, cc) = Self::simple_cmp_cc(cond).unwrap();
        let TStmt::StoreLocal {
            value: then_val, ..
        } = &then_body[0]
        else {
            unreachable!()
        };

        let ereg = match &else_body[0] {
            TStmt::StoreLocal {
                value: else_val, ..
            } => self.resolve_int_atom(else_val, "x11").unwrap(),
            TStmt::If {
                cond: c2,
                then_body: tb2,
                else_body: Some(eb2),
                ..
            } => {
                self.emit_branchless_if_unchecked(c2, tb2, eb2, dst_slot);
                if let Some(r) = self.cur_plan.reg_of(dst_slot) {
                    r.to_string()
                } else {
                    self.emit_load_local(dst_slot, "x11");
                    "x11".to_string()
                }
            }
            _ => unreachable!(),
        };

        let treg = self.resolve_int_atom(then_val, "x10").unwrap();
        let lreg = self.resolve_int_atom(lhs, "x1").unwrap();
        if let TExprKind::IntLit(imm) = rhs.kind {
            if (0..=4095).contains(&imm) {
                self.ins(&format!("cmp {}, #{}", lreg, imm));
            } else {
                let rreg = self.resolve_int_atom(rhs, "x2").unwrap();
                self.ins(&format!("cmp {}, {}", lreg, rreg));
            }
        } else {
            let rreg = self.resolve_int_atom(rhs, "x2").unwrap();
            self.ins(&format!("cmp {}, {}", lreg, rreg));
        }

        if let Some(dreg) = self.cur_plan.reg_of(dst_slot) {
            self.ins(&format!("csel {}, {}, {}, {}", dreg, treg, ereg, cc));
        } else {
            self.ins(&format!("csel x0, {}, {}, {}", treg, ereg, cc));
            self.emit_store_local(dst_slot, "x0");
        }
    }
}

pub(super) fn exprs_same_simple(a: &TExpr, b: &TExpr) -> bool {
    match (&a.kind, &b.kind) {
        (TExprKind::LoadLocal(x), TExprKind::LoadLocal(y)) => x == y,
        (TExprKind::IntLit(x), TExprKind::IntLit(y)) => x == y,
        (
            TExprKind::FieldLoad {
                base: b1,
                offset: o1,
                ..
            },
            TExprKind::FieldLoad {
                base: b2,
                offset: o2,
                ..
            },
        ) => o1 == o2 && exprs_same_simple(b1, b2),
        (
            TExprKind::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
                ..
            },
            TExprKind::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
                ..
            },
        ) => o1 == o2 && exprs_same_simple(l1, l2) && exprs_same_simple(r1, r2),
        _ => false,
    }
}
