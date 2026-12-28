use crate::opt::regalloc::expr_is_leaf;
use crate::sema::ir::{TContract, TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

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
            op: UnaryOp::Not,
            expr: inner,
        } = &cond.kind
        {
            self.emit_cond_branch(inner, target_lbl, !branch_if_true, slot_types);
            return;
        }

        if let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind {
            if matches!(
                lhs.ty,
                Type::Int
                    | Type::U8
                    | Type::Bool
                    | Type::Enum(_, _)
                    | Type::Ptr
                    | Type::Pointer(_)
            ) {
                let jcc = match (op, branch_if_true) {
                    (BinOp::Eq, true) | (BinOp::Neq, false) => Some("je"),
                    (BinOp::Neq, true) | (BinOp::Eq, false) => Some("jne"),
                    (BinOp::Lt, true) | (BinOp::Gte, false) => Some("jl"),
                    (BinOp::Lte, true) | (BinOp::Gt, false) => Some("jle"),
                    (BinOp::Gt, true) | (BinOp::Lte, false) => Some("jg"),
                    (BinOp::Gte, true) | (BinOp::Lt, false) => Some("jge"),
                    _ => None,
                };
                if let Some(jcc) = jcc {
                    if let TExprKind::IntLit(imm) = rhs.kind {
                        if (i32::MIN as i64..=i32::MAX as i64).contains(&imm) {
                            let lreg = if let Some(r) = self.resolve_int_atom(lhs, "rax") {
                                r
                            } else {
                                self.emit_expr(lhs, slot_types);
                                "rax".to_string()
                            };
                            if imm == 0 && matches!(jcc, "je" | "jne") {
                                self.ins(&format!("test {}, {}", lreg, lreg));
                            } else {
                                self.ins(&format!("cmp {}, {}", lreg, imm));
                            }
                            self.ins(&format!("{} {}", jcc, target_lbl));
                            return;
                        }
                    }
                    if Self::is_simple_int_atom(rhs) {
                        let lreg = if let Some(r) = self.resolve_int_atom(lhs, "rax") {
                            r
                        } else {
                            self.emit_expr(lhs, slot_types);
                            "rax".to_string()
                        };
                        let rreg = self.resolve_int_atom(rhs, "rcx").unwrap();
                        self.ins(&format!("cmp {}, {}", lreg, rreg));
                        self.ins(&format!("{} {}", jcc, target_lbl));
                        return;
                    }
                }
            } else if lhs.ty == Type::Float {
                let is_comparison = matches!(
                    op,
                    BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte
                );
                if is_comparison && self.is_simple_flt_expr(rhs) {
                    let lreg = if matches!(lhs.kind, TExprKind::LoadLocal(_)) {
                        self.resolve_simple_flt(lhs, "xmm0").unwrap()
                    } else {
                        self.emit_expr(lhs, slot_types);
                        "xmm0".to_string()
                    };
                    let rreg = self.resolve_simple_flt(rhs, "xmm1").unwrap();
                    self.emit_float_branch(*op, &lreg, &rreg, branch_if_true, target_lbl);
                    return;
                }
            }
        }

        if let TExprKind::LoadLocal(slot) = cond.kind {
            if let Some(r) = self.cur_plan.reg_of(slot) {
                self.ins(&format!("test {}, {}", r, r));
                self.ins(&format!(
                    "{} {}",
                    if branch_if_true { "jnz" } else { "jz" },
                    target_lbl
                ));
                return;
            }
        }

        self.emit_expr(cond, slot_types);
        self.ins("test rax, rax");
        self.ins(&format!(
            "{} {}",
            if branch_if_true { "jnz" } else { "jz" },
            target_lbl
        ));
    }

    /// `ucomisd` sets ZF, PF and CF for NaN. "Less" therefore swaps the
    /// operands to test "above", and equality also looks at the parity flag.
    fn emit_float_branch(&mut self, op: BinOp, l: &str, r: &str, branch_if_true: bool, target: &str) {
        let (a, b, yes, no) = match op {
            BinOp::Lt => (r, l, "ja", "jbe"),
            BinOp::Lte => (r, l, "jae", "jb"),
            BinOp::Gt => (l, r, "ja", "jbe"),
            BinOp::Gte => (l, r, "jae", "jb"),
            _ => (l, r, "je", "jne"),
        };
        self.ins(&format!("ucomisd {}, {}", a, b));
        match op {
            BinOp::Eq | BinOp::Neq if (op == BinOp::Eq) == branch_if_true => {
                let skip = self.next_label("unordered");
                self.ins(&format!("jp {}", skip));
                self.ins(&format!("{} {}", yes, target));
                self.line(&format!("{}:", skip));
            }
            BinOp::Eq | BinOp::Neq => {
                self.ins(&format!("jp {}", target));
                self.ins(&format!("{} {}", no, target));
            }
            _ => self.ins(&format!("{} {}", if branch_if_true { yes } else { no }, target)),
        }
    }

    fn emit_ensures(&mut self, ensures: &[TContract], slot_types: &[Type]) {
        for ens in ensures {
            let ok_lbl = self.next_label("ens_ok");
            self.emit_branch_if_true(&ens.expr, &ok_lbl, slot_types);
            self.emit_trap_with_message(&format!("postcondition '{}' failed", ens.raw_text));
            self.line(&format!("{}:", ok_lbl));
        }
    }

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

    fn is_small_rotatable_cond(cond: &TExpr) -> bool {
        if !expr_is_leaf(cond) {
            return false;
        }
        match &cond.kind {
            TExprKind::LoadLocal(_) | TExprKind::BoolLit(_) => true,
            TExprKind::Unary { expr: i, .. } => Self::is_small_rotatable_cond(i),
            TExprKind::Binary { op, lhs, rhs, .. } => {
                !matches!(op, BinOp::And | BinOp::Or)
                    && Self::is_simple_int_expr(lhs)
                    && Self::is_simple_int_expr(rhs)
            }
            _ => false,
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
                    self.emit_load_local_flt(*src, dst);
                    return true;
                }
                TExprKind::Binary { op, lhs, rhs, .. }
                    if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) =>
                {
                    if matches!(lhs.kind, TExprKind::LoadLocal(s) if s == slot) {
                        let mnem = match op {
                            BinOp::Add => "addsd",
                            BinOp::Sub => "subsd",
                            BinOp::Mul => "mulsd",
                            BinOp::Div => "divsd",
                            _ => unreachable!(),
                        };
                        if let Some(rreg) = self.resolve_simple_flt(rhs, "xmm1") {
                            self.ins(&format!("{} {}, {}", mnem, dst, rreg));
                            return true;
                        }
                        self.emit_expr(rhs, slot_types);
                        self.ins(&format!("{} {}, xmm0", mnem, dst));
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
                self.emit_load_imm(dst, if *b { 1 } else { 0 });
                return true;
            }
            TExprKind::NullLit => {
                self.emit_load_imm(dst, 0);
                return true;
            }
            TExprKind::LoadLocal(src) => {
                self.emit_load_local_int(*src, dst);
                return true;
            }
            TExprKind::Binary { op, lhs, rhs, .. } if value.ty == Type::Int => {
                if matches!(lhs.kind, TExprKind::LoadLocal(s) if s == slot) {
                    if let TExprKind::IntLit(imm) = rhs.kind {
                        if (i32::MIN as i64..=i32::MAX as i64).contains(&imm) {
                            match op {
                                BinOp::Add => { self.ins(&format!("add {}, {}", dst, imm)); return true; }
                                BinOp::Sub => { self.ins(&format!("sub {}, {}", dst, imm)); return true; }
                                BinOp::BitAnd => { self.ins(&format!("and {}, {}", dst, imm)); return true; }
                                BinOp::BitOr => { self.ins(&format!("or {}, {}", dst, imm)); return true; }
                                BinOp::BitXor => { self.ins(&format!("xor {}, {}", dst, imm)); return true; }
                                BinOp::Shl if (0..64).contains(&imm) => { self.ins(&format!("shl {}, {}", dst, imm)); return true; }
                                BinOp::Shr if (0..64).contains(&imm) => { self.ins(&format!("sar {}, {}", dst, imm)); return true; }
                                _ => {}
                            }
                        }
                    }
                    let mnem = match op {
                        BinOp::Add => Some("add"),
                        BinOp::Sub => Some("sub"),
                        BinOp::Mul => Some("imul"),
                        BinOp::BitAnd => Some("and"),
                        BinOp::BitOr => Some("or"),
                        BinOp::BitXor => Some("xor"),
                        _ => None,
                    };
                    if let Some(m) = mnem {
                        if let Some(rreg) = self.resolve_simple_int(rhs, "rcx", "r10") {
                            self.ins(&format!("{} {}, {}", m, dst, rreg));
                            return true;
                        }
                        self.emit_expr(rhs, slot_types);
                        self.ins(&format!("{} {}, rax", m, dst));
                        return true;
                    }
                }
            }
            _ => {}
        }
        false
    }

    pub(super) fn emit_stmt(&mut self, stmt: &TStmt, slot_types: &[Type]) {
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                if slot_types
                    .get(*slot)
                    .map(|t| t.is_value_aggregate(&self.layouts))
                    .unwrap_or(false)
                {
                    let size = slot_types[*slot].size_bytes_with(&self.layouts);
                    self.emit_expr(value, slot_types);
                    self.emit_struct_slot_addr(*slot, "r11");
                    self.emit_copy_bytes_with("r11", "rax", size, "r10");
                    return;
                }
                if self.opt_enabled && self.try_emit_fast_store_local(*slot, value, slot_types) {
                    return;
                }
                self.emit_expr(value, slot_types);
                if value.ty == Type::Float {
                    self.emit_store_local_flt(*slot, "xmm0");
                } else {
                    self.emit_store_local_int(*slot, "rax");
                }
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
                    let stride = size as i64;
                    self.emit_expr(base, slot_types);
                    self.ins("sub rsp, 16");
                    self.ins("mov qword ptr [rsp], rax");
                    self.emit_expr(index, slot_types);
                    self.ins("sub rsp, 16");
                    self.ins("mov qword ptr [rsp], rax");
                    self.emit_expr(value, slot_types);
                    self.ins("mov rcx, qword ptr [rsp]");
                    self.ins("add rsp, 16");
                    self.ins("mov rdx, qword ptr [rsp]");
                    self.ins("add rsp, 16");
                    if *is_slice {
                        if *check_bounds {
                            let ok_lbl = self.next_label("bnd_ok");
                            self.ins("mov r10, qword ptr [rdx + 8]");
                            self.ins("cmp rcx, r10");
                            self.ins(&format!("jb {}", ok_lbl));
                            self.emit_trap_with_message("array index out of bounds");
                            self.line(&format!("{}:", ok_lbl));
                        }
                        self.ins("mov rdx, qword ptr [rdx]");
                    }
                    if stride == 8 {
                        self.ins("shl rcx, 3");
                    } else if stride != 1 {
                        self.emit_load_imm("r10", stride);
                        self.ins("imul rcx, r10");
                    }
                    self.ins("add rdx, rcx");
                    self.emit_copy_bytes_with("rdx", "rax", size, "r10");
                    return;
                }
                // Fast path 1: Fused compound element update `arr[idx] op= rhs`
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
                                    let breg = self.resolve_simple_base(base, "rdx").unwrap();
                                    let base_ptr = if *is_slice {
                                        self.ins(&format!("mov rdx, qword ptr [{}]", breg));
                                        "rdx".to_string()
                                    } else {
                                        breg
                                    };
                                    let ireg = self.resolve_simple_int(index, "rcx", "r10").unwrap();
                                    let mnem = match op {
                                        BinOp::Add => "addsd",
                                        BinOp::Sub => "subsd",
                                        BinOp::Mul => "mulsd",
                                        BinOp::Div => "divsd",
                                        _ => unreachable!(),
                                    };
                                    self.ins(&format!(
                                        "movsd xmm1, qword ptr [{} + {} * 8]",
                                        base_ptr, ireg
                                    ));
                                    self.ins(&format!("{} xmm1, xmm0", mnem));
                                    self.ins(&format!(
                                        "movsd qword ptr [{} + {} * 8], xmm1",
                                        base_ptr, ireg
                                    ));
                                    return;
                                }
                                if *elem_ty == Type::Int
                                    && matches!(
                                        op,
                                        BinOp::Add
                                            | BinOp::Sub
                                            | BinOp::BitAnd
                                            | BinOp::BitOr
                                            | BinOp::BitXor
                                    )
                                {
                                    self.emit_expr(rhs, slot_types);
                                    let breg = self.resolve_simple_base(base, "rdx").unwrap();
                                    let base_ptr = if *is_slice {
                                        self.ins(&format!("mov rdx, qword ptr [{}]", breg));
                                        "rdx".to_string()
                                    } else {
                                        breg
                                    };
                                    let ireg = self.resolve_simple_int(index, "rcx", "r10").unwrap();
                                    let mnem = match op {
                                        BinOp::Add => "add",
                                        BinOp::Sub => "sub",
                                        BinOp::BitAnd => "and",
                                        BinOp::BitOr => "or",
                                        BinOp::BitXor => "xor",
                                        _ => unreachable!(),
                                    };
                                    self.ins(&format!(
                                        "{} qword ptr [{} + {} * 8], rax",
                                        mnem, base_ptr, ireg
                                    ));
                                    return;
                                }
                            }
                        }
                    }
                }

                // Fast path 2: Zero-stack-push indexed store
                // A call in the RHS can mutate a field used by the index, even
                // if the array itself is a local. Capture that index first.
                let safe_reorder = expr_is_leaf(value)
                    || (matches!(base.kind, TExprKind::LoadLocal(_))
                        && crate::opt::fold::is_local_only_expr(index));
                if self.opt_enabled && safe_reorder && self.can_resolve_base_and_idx(base, index) {
                    self.emit_expr(value, slot_types);
                    let breg = self.resolve_simple_base(base, "rdx").unwrap();
                    let ireg = self.resolve_simple_int(index, "rcx", "r10").unwrap();
                    if *is_slice {
                        if *check_bounds {
                            let ok_lbl = self.next_label("bnd_ok");
                            self.ins(&format!("mov r10, qword ptr [{} + 8]", breg));
                            self.ins(&format!("cmp {}, r10", ireg));
                            self.ins(&format!("jb {}", ok_lbl));
                            self.emit_trap_with_message("array index out of bounds");
                            self.line(&format!("{}:", ok_lbl));
                        }
                        self.ins(&format!("mov rdx, qword ptr [{}]", breg));
                        if *elem_ty == Type::U8 {
                            self.ins(&format!("mov byte ptr [rdx + {}], al", ireg));
                        } else if *elem_ty == Type::Float {
                            self.ins(&format!("movsd qword ptr [rdx + {} * 8], xmm0", ireg));
                        } else {
                            self.ins(&format!("mov qword ptr [rdx + {} * 8], rax", ireg));
                        }
                        return;
                    }
                    if *elem_ty == Type::U8 {
                        self.ins(&format!("mov byte ptr [{} + {}], al", breg, ireg));
                    } else if *elem_ty == Type::Float {
                        self.ins(&format!("movsd qword ptr [{} + {} * 8], xmm0", breg, ireg));
                    } else {
                        self.ins(&format!("mov qword ptr [{} + {} * 8], rax", breg, ireg));
                    }
                    return;
                }

                // General fallback
                self.emit_expr(base, slot_types);
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                self.emit_expr(index, slot_types);
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                self.emit_expr(value, slot_types);
                self.ins("mov rcx, qword ptr [rsp]");
                self.ins("add rsp, 16");
                self.ins("mov rdx, qword ptr [rsp]");
                self.ins("add rsp, 16");

                if *is_slice {
                    if *check_bounds {
                        let ok_lbl = self.next_label("bnd_ok");
                        self.ins("mov r10, qword ptr [rdx + 8]");
                        self.ins("cmp rcx, r10");
                        self.ins(&format!("jb {}", ok_lbl));
                        self.emit_trap_with_message("array index out of bounds");
                        self.line(&format!("{}:", ok_lbl));
                    }
                    self.ins("mov rdx, qword ptr [rdx]");
                }

                if *elem_ty == Type::U8 {
                    self.ins("mov byte ptr [rdx + rcx], al");
                } else if *elem_ty == Type::Float {
                    self.ins("movsd qword ptr [rdx + rcx * 8], xmm0");
                } else {
                    self.ins("mov qword ptr [rdx + rcx * 8], rax");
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
                    self.ins("sub rsp, 16");
                    self.ins("mov qword ptr [rsp], rax");
                    self.emit_expr(value, slot_types);
                    self.ins("mov rdx, qword ptr [rsp]");
                    self.ins("add rsp, 16");
                    if *offset > 0 {
                        self.ins(&format!("add rdx, {}", offset));
                    }
                    self.emit_copy_bytes_with("rdx", "rax", size, "r10");
                    return;
                }
                if self.opt_enabled && matches!(base.kind, TExprKind::LoadLocal(_)) {
                    self.emit_expr(value, slot_types);
                    let breg = self.resolve_int_atom(base, "rdx").unwrap();
                    if *field_ty == Type::Float {
                        self.ins(&format!("movsd qword ptr [{} + {}], xmm0", breg, offset));
                    } else {
                        self.ins(&format!("mov qword ptr [{} + {}], rax", breg, offset));
                    }
                    return;
                }
                self.emit_expr(base, slot_types);
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                self.emit_expr(value, slot_types);
                self.ins("mov rdx, qword ptr [rsp]");
                self.ins("add rsp, 16");
                if *field_ty == Type::Float {
                    self.ins(&format!("movsd qword ptr [rdx + {}], xmm0", offset));
                } else {
                    self.ins(&format!("mov qword ptr [rdx + {}], rax", offset));
                }
            }
            TStmt::Expr(expr) => self.emit_expr(expr, slot_types),
            TStmt::Block(stmts) => {
                for s in stmts {
                    self.emit_stmt(s, slot_types);
                }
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
                self.ins("mov ecx, 1");
                self.emit_shadowed_call("exit");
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
                        self.ins("mov r10, rax");
                        let size = self.current_return_type.size_bytes_with(&self.layouts);
                        if let Some(rslot) = self.current_result_slot.filter(|_| !runtime_ensures.is_empty()) {
                            // The conditions read `result` from its own slot.
                            self.emit_struct_slot_addr(rslot, "r11");
                            self.emit_copy_bytes_with("r11", "r10", size, "rax");
                            self.emit_ensures(runtime_ensures, slot_types);
                            self.emit_struct_slot_addr(rslot, "r10");
                        }
                        self.emit_hidden_ret_addr("r11");
                        self.ins("mov r11, qword ptr [r11]");
                        self.emit_copy_bytes_with("r11", "r10", size, "rax");
                        self.ins("mov rax, r11");
                    }
                    if self.cur_leaf_no_frame {
                        self.ins("ret");
                    } else {
                        let ret = self.current_ret_label.clone();
                        self.ins(&format!("jmp {}", ret));
                    }
                    return;
                }
                if let Some(expr) = value {
                    self.emit_expr(expr, slot_types);
                    if !runtime_ensures.is_empty() {
                        if let Some(rslot) = self.current_result_slot {
                            let is_flt = self.current_return_type == Type::Float;
                            if is_flt {
                                self.emit_store_local_flt(rslot, "xmm0");
                            } else {
                                self.emit_store_local_int(rslot, "rax");
                            }
                            self.emit_ensures(runtime_ensures, slot_types);
                            if is_flt {
                                self.emit_load_local_flt(rslot, "xmm0");
                            } else {
                                self.emit_load_local_int(rslot, "rax");
                            }
                        }
                    }
                } else {
                    self.emit_ensures(runtime_ensures, slot_types);
                    self.ins("xor eax, eax");
                }
                if self.cur_leaf_no_frame {
                    self.ins("ret");
                } else {
                    let ret = self.current_ret_label.clone();
                    self.ins(&format!("jmp {}", ret));
                }
            }
            TStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if self.opt_enabled {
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
                    for s in then_body {
                        self.emit_stmt(s, slot_types);
                    }
                    let then_term = matches!(
                        then_body.last(),
                        Some(TStmt::Return { .. } | TStmt::Break | TStmt::Continue)
                    );
                    if !then_term {
                        self.ins(&format!("jmp {}", end_lbl));
                    }
                    self.line(&format!("{}:", else_lbl));
                    for s in else_stmts {
                        self.emit_stmt(s, slot_types);
                    }
                    self.line(&format!("{}:", end_lbl));
                } else {
                    let end_lbl = self.next_label("endif");
                    self.emit_branch_if_false(cond, &end_lbl, slot_types);
                    for s in then_body {
                        self.emit_stmt(s, slot_types);
                    }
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
                            for s in &body[..body.len() - 1] {
                                self.emit_stmt(s, slot_types);
                            }
                            self.loop_stack.pop();
                            self.emit_branch_if_false(break_cond, &start_lbl, slot_types);
                            self.line(&format!("{}:", end_lbl));
                            return;
                        }
                    }
                    let start_lbl = self.next_label("while_start");
                    let end_lbl = self.next_label("while_end");
                    self.line(&format!("{}:", start_lbl));
                    self.loop_stack.push((start_lbl.clone(), end_lbl.clone()));
                    for s in body {
                        self.emit_stmt(s, slot_types);
                    }
                    self.loop_stack.pop();
                    let body_term = matches!(
                        body.last(),
                        Some(TStmt::Return { .. } | TStmt::Break | TStmt::Continue)
                    );
                    if !body_term {
                        self.ins(&format!("jmp {}", start_lbl));
                    }
                    self.line(&format!("{}:", end_lbl));
                    return;
                }

                if self.opt_enabled && !has_rt_inv && Self::is_small_rotatable_cond(cond) {
                    let body_lbl = self.next_label("while_body");
                    let cond_lbl = self.next_label("while_cond");
                    let end_lbl = self.next_label("while_end");
                    self.emit_branch_if_false(cond, &end_lbl, slot_types);
                    self.line(&format!("{}:", body_lbl));
                    self.loop_stack.push((cond_lbl.clone(), end_lbl.clone()));
                    for s in body {
                        self.emit_stmt(s, slot_types);
                    }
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
                for s in body {
                    self.emit_stmt(s, slot_types);
                }
                self.loop_stack.pop();
                self.ins(&format!("jmp {}", start_lbl));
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

                if self.opt_enabled && !has_rt_inv {
                    if let Some(c) = cond {
                        if Self::is_small_rotatable_cond(c) {
                            let body_lbl = self.next_label("for_body");
                            let step_lbl = self.next_label("for_step");
                            let end_lbl = self.next_label("for_end");
                            self.emit_branch_if_false(c, &end_lbl, slot_types);
                            self.line(&format!("{}:", body_lbl));
                            self.loop_stack.push((step_lbl.clone(), end_lbl.clone()));
                            for s in body {
                                self.emit_stmt(s, slot_types);
                            }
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
                for s in body {
                    self.emit_stmt(s, slot_types);
                }
                self.loop_stack.pop();

                self.line(&format!("{}:", step_lbl));
                if let Some(step_stmt) = step {
                    self.emit_stmt(step_stmt, slot_types);
                }
                self.ins(&format!("jmp {}", cond_lbl));
                self.line(&format!("{}:", end_lbl));
            }
            TStmt::Break => {
                let (_, break_lbl) = self.loop_stack.last().expect("break outside loop").clone();
                self.ins(&format!("jmp {}", break_lbl));
            }
            TStmt::Continue => {
                let (cont_lbl, _) = self
                    .loop_stack
                    .last()
                    .expect("continue outside loop")
                    .clone();
                self.ins(&format!("jmp {}", cont_lbl));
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

    fn simple_cmp_cmov(cond: &TExpr) -> Option<(&TExpr, &TExpr, &'static str)> {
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
            BinOp::Eq => "cmove",
            BinOp::Neq => "cmovne",
            BinOp::Lt => "cmovl",
            BinOp::Lte => "cmovle",
            BinOp::Gt => "cmovg",
            BinOp::Gte => "cmovge",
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
        let (lhs, rhs, _) = Self::simple_cmp_cmov(cond)?;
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
                let reads_dst =
                    |e: &TExpr| matches!(e.kind, TExprKind::LoadLocal(s) if s == *dst_slot);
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
        let (lhs, rhs, cmov) = Self::simple_cmp_cmov(cond).unwrap();
        let TStmt::StoreLocal {
            value: then_val, ..
        } = &then_body[0]
        else {
            unreachable!()
        };

        // Evaluate else into `rax`
        match &else_body[0] {
            TStmt::StoreLocal {
                value: else_val, ..
            } => {
                let ereg = self.resolve_int_atom(else_val, "rax").unwrap();
                if ereg != "rax" {
                    self.ins(&format!("mov rax, {}", ereg));
                }
            }
            TStmt::If {
                cond: c2,
                then_body: tb2,
                else_body: Some(eb2),
                ..
            } => {
                self.emit_branchless_if_unchecked(c2, tb2, eb2, dst_slot);
                self.emit_load_local_int(dst_slot, "rax");
            }
            _ => unreachable!(),
        }

        let treg = self.resolve_int_atom(then_val, "r10").unwrap();
        let lreg = self.resolve_int_atom(lhs, "rcx").unwrap();
        if let TExprKind::IntLit(imm) = rhs.kind {
            if (i32::MIN as i64..=i32::MAX as i64).contains(&imm) {
                self.ins(&format!("cmp {}, {}", lreg, imm));
            } else {
                let rreg = self.resolve_int_atom(rhs, "r11").unwrap();
                self.ins(&format!("cmp {}, {}", lreg, rreg));
            }
        } else {
            let rreg = self.resolve_int_atom(rhs, "r11").unwrap();
            self.ins(&format!("cmp {}, {}", lreg, rreg));
        }

        self.ins(&format!("{} rax, {}", cmov, treg));
        self.emit_store_local_int(dst_slot, "rax");
    }
}

fn exprs_same_simple(a: &TExpr, b: &TExpr) -> bool {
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
