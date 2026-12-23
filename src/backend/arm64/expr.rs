use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::Codegen;

impl Codegen {
    /// Evaluates expression: Float result in `d0`, all other results in `x0`.
    pub(super) fn emit_expr(&mut self, expr: &TExpr, slot_types: &[Type]) {
        match &expr.kind {
            TExprKind::IntLit(v) => self.emit_load_imm("x0", *v),
            TExprKind::EncodedInt(enc) => self.emit_encoded_int(*enc),
            TExprKind::FloatLit(v) => self.emit_load_flt_imm("d0", *v),
            TExprKind::BoolLit(b) => self.ins(&format!("mov x0, #{}", if *b { 1 } else { 0 })),
            TExprKind::NullLit => self.ins("mov x0, #0"),
            TExprKind::StrLit(s) => {
                let lbl = self.intern_string(s);
                self.ins(&format!("adrp x0, {}@PAGE", lbl));
                self.ins(&format!("add x0, x0, {}@PAGEOFF", lbl));
            }
            TExprKind::EncryptedStr { bytes, key, step } => {
                self.emit_encrypted_str(bytes, *key, *step);
            }
            TExprKind::LoadLocal(slot) => {
                if slot_types.get(*slot).map(|t| t.is_value_aggregate(&self.layouts)).unwrap_or(false) {
                    self.emit_struct_slot_addr(*slot, "x0");
                } else {
                    let reg = if slot_types.get(*slot) == Some(&Type::Float) {
                        "d0"
                    } else {
                        "x0"
                    };
                    self.emit_load_local(*slot, reg);
                }
            }
            TExprKind::Unary { op, expr: inner } => {
                if self.opt_enabled && inner.ty != Type::Float {
                    if let Some(src) = self.resolve_int_atom(inner, "x0") {
                        match op {
                            UnaryOp::Neg => self.ins(&format!("neg x0, {}", src)),
                            UnaryOp::Not => self.ins(&format!("eor x0, {}, #1", src)),
                            UnaryOp::BitNot => {
                                self.ins(&format!("mvn x0, {}", src));
                                if inner.ty == Type::U8 {
                                    self.ins("and x0, x0, #255");
                                }
                            }
                        }
                        return;
                    }
                }
                self.emit_expr(inner, slot_types);
                match op {
                    UnaryOp::Neg => {
                        self.ins(if inner.ty == Type::Float {
                            "fneg d0, d0"
                        } else {
                            "neg x0, x0"
                        });
                    }
                    UnaryOp::Not => self.ins("eor x0, x0, #1"),
                    UnaryOp::BitNot => {
                        self.ins("mvn x0, x0");
                        if inner.ty == Type::U8 {
                            self.ins("and x0, x0, #255");
                        }
                    }
                }
            }
            TExprKind::Cast {
                expr: inner,
                from_ty,
                to_ty,
            } => {
                self.emit_expr(inner, slot_types);
                match (from_ty, to_ty) {
                    (Type::Int | Type::U8, Type::Float) => self.ins("scvtf d0, x0"),
                    (Type::Float, Type::Int) => self.ins("fcvtzs x0, d0"),
                    (Type::Float, Type::U8) => {
                        self.ins("fcvtzs x0, d0");
                        self.ins("and x0, x0, #255");
                    }
                    (_, Type::U8) => self.ins("and x0, x0, #255"),
                    _ => {}
                }
            }
            TExprKind::Binary {
                op,
                lhs,
                rhs,
                check_div_zero,
            } => {
                self.emit_binary(*op, lhs, rhs, *check_div_zero, slot_types);
            }
            TExprKind::FuncRef { target_sym } => {
                self.ins(&format!("adrp x0, {}@PAGE", target_sym));
                self.ins(&format!("add x0, x0, {}@PAGEOFF", target_sym));
            }
            TExprKind::CallIndirect { callee, args } => {
                self.emit_call_indirect(callee, args, slot_types);
            }
            TExprKind::Call {
                target_sym,
                args,
                ret_is_i32,
                runtime_requires,
                ..
            } => {
                let sret_rel = if expr.ty.is_value_aggregate(&self.layouts) {
                    self.cur_expr_scratch
                        .get(&(expr as *const TExpr as usize))
                        .map(|(r, _)| *r)
                } else {
                    None
                };
                self.emit_call(
                    target_sym,
                    args,
                    *ret_is_i32,
                    runtime_requires,
                    slot_types,
                    &expr.ty,
                    sret_rel,
                );
                if expr.ty.is_value_aggregate(&self.layouts) {
                    self.emit_expr_scratch_addr(expr, "x0");
                }
            }
            TExprKind::IndexLoad {
                base,
                index,
                elem_ty,
                is_slice,
                check_bounds,
            } => {
                if elem_ty.is_value_aggregate(&self.layouts) {
                    self.emit_expr(base, slot_types);
                    self.ins("str x0, [sp, #-16]!");
                    self.emit_expr(index, slot_types);
                    self.ins("ldr x1, [sp], #16");
                    if *is_slice {
                        if *check_bounds {
                            let ok_lbl = self.next_label("bnd_ok");
                            self.ins("ldr x10, [x1, #8]");
                            self.ins("cmp x0, x10");
                            self.ins(&format!("b.lo {}", ok_lbl));
                            self.emit_trap_with_message("array index out of bounds");
                            self.line(&format!("{}:", ok_lbl));
                        }
                        self.ins("ldr x1, [x1]");
                    }
                    let stride = elem_ty.size_bytes_with(&self.layouts);
                    self.emit_load_imm("x10", stride as i64);
                    self.ins("mul x10, x0, x10");
                    self.ins("add x0, x1, x10");
                    return;
                }
                if self.opt_enabled && self.can_resolve_base_and_idx(base, index) {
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
                            self.ins(&format!("ldrb w0, [x1, {}]", ireg));
                        } else if *elem_ty == Type::Float {
                            self.ins(&format!("ldr d0, [x1, {}, lsl #3]", ireg));
                        } else {
                            self.ins(&format!("ldr x0, [x1, {}, lsl #3]", ireg));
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
                            self.ins(&format!("ldrb w0, [{}, #{}]", base_ptr, k));
                            return;
                        }
                        if *elem_ty != Type::U8 && k >= 0 && k * 8 <= 32760 {
                            let l = if *elem_ty == Type::Float { "ldr d0" } else { "ldr x0" };
                            self.ins(&format!("{}, [{}, #{}]", l, base_ptr, k * 8));
                            return;
                        }
                    }
                    let ireg = self.resolve_simple_int(index, "x2", "x10").unwrap();
                    if *elem_ty == Type::U8 {
                        self.ins(&format!("ldrb w0, [{}, {}]", base_ptr, ireg));
                    } else if *elem_ty == Type::Float {
                        self.ins(&format!("ldr d0, [{}, {}, lsl #3]", base_ptr, ireg));
                    } else {
                        self.ins(&format!("ldr x0, [{}, {}, lsl #3]", base_ptr, ireg));
                    }
                    return;
                }

                self.emit_expr(base, slot_types);
                self.ins("str x0, [sp, #-16]!");
                self.emit_expr(index, slot_types);
                self.ins("ldr x1, [sp], #16");
                if *is_slice {
                    if *check_bounds {
                        let ok_lbl = self.next_label("bnd_ok");
                        self.ins("ldr x10, [x1, #8]");
                        self.ins("cmp x0, x10");
                        self.ins(&format!("b.lo {}", ok_lbl));
                        self.emit_trap_with_message("array index out of bounds");
                        self.line(&format!("{}:", ok_lbl));
                    }
                    self.ins("ldr x1, [x1]");
                }
                if *elem_ty == Type::U8 {
                    self.ins("ldrb w0, [x1, x0]");
                } else if *elem_ty == Type::Float {
                    self.ins("ldr d0, [x1, x0, lsl #3]");
                } else {
                    self.ins("ldr x0, [x1, x0, lsl #3]");
                }
            }
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty,
            } => {
                let breg = if self.opt_enabled && !base.ty.is_value_aggregate(&self.layouts) {
                    if let Some(r) = self.resolve_int_atom(base, "x0") {
                        r
                    } else {
                        self.emit_expr(base, slot_types);
                        "x0".to_string()
                    }
                } else {
                    self.emit_expr(base, slot_types);
                    "x0".to_string()
                };
                if field_ty.is_value_aggregate(&self.layouts) {
                    if breg != "x0" {
                        self.ins(&format!("mov x0, {}", breg));
                    }
                    if *offset > 0 {
                        self.emit_load_imm("x10", *offset as i64);
                        self.ins("add x0, x0, x10");
                    }
                    return;
                }
                let dst = if *field_ty == Type::Float { "d0" } else { "x0" };
                if *offset % 8 == 0 && *offset <= 32760 {
                    self.ins(&format!("ldr {}, [{}, #{}]", dst, breg, offset));
                } else {
                    self.emit_load_imm("x10", *offset as i64);
                    self.ins(&format!("add x9, {}, x10", breg));
                    self.ins(&format!("ldr {}, [x9]", dst));
                }
            }
            TExprKind::SliceLen { slice } => {
                let sreg = if self.opt_enabled {
                    if let Some(r) = self.resolve_int_atom(slice, "x0") {
                        r
                    } else {
                        self.emit_expr(slice, slot_types);
                        "x0".to_string()
                    }
                } else {
                    self.emit_expr(slice, slot_types);
                    "x0".to_string()
                };
                self.ins(&format!("ldr x0, [{}, #8]", sreg));
            }
            TExprKind::SlicePtr { slice } => {
                let sreg = if self.opt_enabled {
                    if let Some(r) = self.resolve_int_atom(slice, "x0") {
                        r
                    } else {
                        self.emit_expr(slice, slot_types);
                        "x0".to_string()
                    }
                } else {
                    self.emit_expr(slice, slot_types);
                    "x0".to_string()
                };
                self.ins(&format!("ldr x0, [{}]", sreg));
            }
            TExprKind::StrLen { expr: inner } => {
                self.emit_expr(inner, slot_types);
                self.ins("bl _strlen");
            }
            TExprKind::StrBuild { parts, arena_slot } => {
                self.emit_str_build(parts, *arena_slot, slot_types);
            }
            TExprKind::NewArray {
                elem_ty,
                len,
                check_non_neg,
                arena_slot,
            } => {
                self.emit_expr(len, slot_types);
                if *check_non_neg {
                    let ok_lbl = self.next_label("len_ok");
                    self.ins("cmp x0, #0");
                    self.ins(&format!("b.ge {}", ok_lbl));
                    self.emit_trap_with_message("negative allocation length");
                    self.line(&format!("{}:", ok_lbl));
                }
                let stride = elem_ty.size_bytes_with(&self.layouts);
                if let Some(a_slot) = arena_slot {
                    if stride == 8 {
                        self.ins("lsl x1, x0, #3");
                    } else if stride == 1 {
                        self.ins("mov x1, x0");
                    } else {
                        self.emit_load_imm("x10", stride as i64);
                        self.ins("mul x1, x0, x10");
                    }
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.emit_load_imm("x1", stride as i64);
                    self.ins("bl _calloc");
                }
            }
            TExprKind::MakeSlice {
                elem_ty,
                len,
                check_non_neg,
                arena_slot,
            } => {
                self.emit_expr(len, slot_types);
                if *check_non_neg {
                    let ok_lbl = self.next_label("len_ok");
                    self.ins("cmp x0, #0");
                    self.ins(&format!("b.ge {}", ok_lbl));
                    self.emit_trap_with_message("negative allocation length");
                    self.line(&format!("{}:", ok_lbl));
                }
                self.ins("str x0, [sp, #-16]!");
                let stride = elem_ty.size_bytes_with(&self.layouts);
                if let Some(a_slot) = arena_slot {
                    if stride == 8 {
                        self.ins("lsl x1, x0, #3");
                    } else if stride == 1 {
                        self.ins("mov x1, x0");
                    } else {
                        self.emit_load_imm("x10", stride as i64);
                        self.ins("mul x1, x0, x10");
                    }
                    self.emit_arena_alloc_call(*a_slot);
                    self.ins("str x0, [sp, #-16]!");
                    self.ins("mov x1, #16");
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.emit_load_imm("x1", stride as i64);
                    self.ins("bl _calloc");
                    self.ins("str x0, [sp, #-16]!");
                    self.ins("mov x0, #1");
                    self.ins("mov x1, #16");
                    self.ins("bl _calloc");
                }
                self.ins("ldr x1, [sp], #16");
                self.ins("ldr x2, [sp], #16");
                self.ins("str x1, [x0]");
                self.ins("str x2, [x0, #8]");
            }
            TExprKind::ArrayLit {
                elem_ty,
                elems,
                arena_slot,
            } => {
                let n = elems.len() as i64;
                let stride = elem_ty.size_bytes_with(&self.layouts) as i64;
                if elem_ty.is_value_aggregate(&self.layouts) {
                    if let Some(a_slot) = arena_slot {
                        self.emit_load_imm("x1", (n.max(1)) * stride);
                        self.emit_arena_alloc_call(*a_slot);
                    } else {
                        self.emit_load_imm("x0", n.max(1));
                        self.emit_load_imm("x1", stride);
                        self.ins("bl _calloc");
                    }
                    self.ins("str x0, [sp, #-16]!");
                    for (i, e) in elems.iter().enumerate() {
                        self.emit_expr(e, slot_types);
                        self.ins("ldr x9, [sp]");
                        let off = (i as i64) * stride;
                        if off > 0 {
                            self.emit_load_imm("x10", off);
                            self.ins("add x1, x9, x10");
                        } else {
                            self.ins("mov x1, x9");
                        }
                        let size = elem_ty.size_bytes_with(&self.layouts);
                        self.emit_copy_bytes("x1", "x0", size);
                    }
                    if let Some(a_slot) = arena_slot {
                        self.ins("mov x1, #16");
                        self.emit_arena_alloc_call(*a_slot);
                    } else {
                        self.ins("mov x0, #1");
                        self.ins("mov x1, #16");
                        self.ins("bl _calloc");
                    }
                    self.ins("ldr x1, [sp], #16");
                    self.emit_load_imm("x2", n);
                    self.ins("str x1, [x0]");
                    self.ins("str x2, [x0, #8]");
                    return;
                }
                if let Some(a_slot) = arena_slot {
                    self.emit_load_imm("x1", (n.max(1)) * stride);
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.emit_load_imm("x0", n.max(1));
                    self.emit_load_imm("x1", stride);
                    self.ins("bl _calloc");
                }
                self.ins("str x0, [sp, #-16]!");

                for (i, e) in elems.iter().enumerate() {
                    self.emit_expr(e, slot_types);
                    self.ins("ldr x9, [sp]");
                    let off = (i as i64) * stride;
                    if *elem_ty == Type::U8 {
                        if off <= 4095 {
                            self.ins(&format!("strb w0, [x9, #{}]", off));
                        } else {
                            self.emit_load_imm("x10", off);
                            self.ins("strb w0, [x9, x10]");
                        }
                    } else {
                        let reg = if *elem_ty == Type::Float { "d0" } else { "x0" };
                        if off % 8 == 0 && off <= 32760 {
                            self.ins(&format!("str {}, [x9, #{}]", reg, off));
                        } else {
                            self.emit_load_imm("x10", off);
                            self.ins(&format!("str {}, [x9, x10]", reg));
                        }
                    }
                }

                if let Some(a_slot) = arena_slot {
                    self.ins("mov x1, #16");
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.ins("mov x0, #1");
                    self.ins("mov x1, #16");
                    self.ins("bl _calloc");
                }
                self.ins("ldr x1, [sp], #16");
                self.emit_load_imm("x2", n);
                self.ins("str x1, [x0]");
                self.ins("str x2, [x0, #8]");
            }
            TExprKind::NewStruct {
                size_bytes,
                field_inits,
                arena_slot,
                ..
            } => {
                if expr.ty.is_value_aggregate(&self.layouts) {
                    let total = expr.ty.size_bytes_with(&self.layouts);
                    let mut zoff = 0usize;
                    while zoff < total {
                        self.emit_expr_scratch_addr(expr, "x9");
                        if zoff > 0 {
                            self.emit_load_imm("x10", zoff as i64);
                            self.ins("add x9, x9, x10");
                        }
                        self.ins("str xzr, [x9]");
                        zoff += 8;
                    }
                    for (offset, fty, fexpr) in field_inits {
                        self.emit_expr(fexpr, slot_types);
                        if fty.is_value_aggregate(&self.layouts) {
                            self.emit_expr_scratch_addr(expr, "x1");
                            if *offset > 0 {
                                self.emit_load_imm("x10", *offset as i64);
                                self.ins("add x1, x1, x10");
                            }
                            let size = fty.size_bytes_with(&self.layouts);
                            self.emit_copy_bytes("x1", "x0", size);
                        } else {
                            self.emit_expr_scratch_addr(expr, "x9");
                            if *offset > 0 {
                                self.emit_load_imm("x10", *offset as i64);
                                self.ins("add x9, x9, x10");
                            }
                            let reg = if *fty == Type::Float { "d0" } else { "x0" };
                            self.ins(&format!("str {}, [x9]", reg));
                        }
                    }
                    self.emit_expr_scratch_addr(expr, "x0");
                    return;
                }
                if let Some(a_slot) = arena_slot {
                    self.emit_load_imm("x1", *size_bytes as i64);
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.ins("mov x0, #1");
                    self.emit_load_imm("x1", *size_bytes as i64);
                    self.ins("bl _calloc");
                }
                self.ins("str x0, [sp, #-16]!");
                for (offset, fty, fexpr) in field_inits {
                    self.emit_expr(fexpr, slot_types);
                    self.ins("ldr x9, [sp]");
                    let reg = if *fty == Type::Float { "d0" } else { "x0" };
                    if *offset % 8 == 0 && *offset <= 32760 {
                        self.ins(&format!("str {}, [x9, #{}]", reg, offset));
                    } else {
                        self.emit_load_imm("x10", *offset as i64);
                        self.ins(&format!("str {}, [x9, x10]", reg));
                    }
                }
                self.ins("ldr x0, [sp], #16");
            }
            TExprKind::Move { slot } => {
                if slot_types.get(*slot).map(|t| t.is_value_aggregate(&self.layouts)).unwrap_or(false) {
                    self.emit_struct_slot_addr(*slot, "x0");
                } else {
                    let reg = if slot_types.get(*slot) == Some(&Type::Float) {
                        "d0"
                    } else {
                        "x0"
                    };
                    self.emit_load_local(*slot, reg);
                }
            }
            TExprKind::BuiltinFree { ptr_expr, is_slice } => {
                self.emit_expr(ptr_expr, slot_types);
                if *is_slice {
                    let skip_lbl = self.next_label("free_skip");
                    self.ins(&format!("cbz x0, {}", skip_lbl));
                    self.ins("str x0, [sp, #-16]!");
                    self.ins("ldr x0, [x0]");
                    self.ins("bl _free");
                    self.ins("ldr x0, [sp], #16");
                    self.ins("bl _free");
                    self.line(&format!("{}:", skip_lbl));
                } else {
                    self.ins("bl _free");
                }
            }
            TExprKind::BuiltinPrint { newline, args } => {
                self.emit_print(*newline, args, slot_types);
            }
        }
    }

    fn is_direct_call_arg(expr: &TExpr) -> bool {
        matches!(
            expr.kind,
            TExprKind::IntLit(_)
                | TExprKind::FloatLit(_)
                | TExprKind::BoolLit(_)
                | TExprKind::NullLit
                | TExprKind::StrLit(_)
                | TExprKind::LoadLocal(_)
        )
    }

    fn emit_direct_arg_into(&mut self, arg: &TExpr, is_flt: bool, idx: usize) {
        let reg = format!("{}{}", if is_flt { "d" } else { "x" }, idx);
        match &arg.kind {
            TExprKind::IntLit(v) => self.emit_load_imm(&reg, *v),
            TExprKind::FloatLit(v) => self.emit_load_flt_imm(&reg, *v),
            TExprKind::BoolLit(b) => self.ins(&format!("mov {}, #{}", reg, if *b { 1 } else { 0 })),
            TExprKind::NullLit => self.ins(&format!("mov {}, #0", reg)),
            TExprKind::StrLit(s) => {
                let lbl = self.intern_string(s);
                self.ins(&format!("adrp {}, {}@PAGE", reg, lbl));
                self.ins(&format!("add {}, {}, {}@PAGEOFF", reg, reg, lbl));
            }
            TExprKind::LoadLocal(slot) => self.emit_load_local(*slot, &reg),
            _ => unreachable!(),
        }
    }

    fn emit_call(
        &mut self,
        target_sym: &str,
        args: &[TExpr],
        ret_is_i32: bool,
        runtime_requires: &[(TExpr, String)],
        slot_types: &[Type],
        _ret_ty: &Type,
        sret_rel: Option<usize>,
    ) {
        for (req_expr, msg) in runtime_requires {
            let ok_lbl = self.next_label("req_ok");
            self.emit_branch_if_true(req_expr, &ok_lbl, slot_types);
            self.emit_trap_with_message(msg);
            self.line(&format!("{}:", ok_lbl));
        }
        let has_vs_arg = args.iter().any(|a| a.ty.is_value_aggregate(&self.layouts));
        let force_general = sret_rel.is_some() || has_vs_arg;

        if !force_general && args.is_empty() {
            self.ins(&format!("bl {}", target_sym));
            if ret_is_i32 {
                self.ins("sxtw x0, w0");
            }
            return;
        }

        // Fast path 1: single-argument call (zero stack traffic)
        if !force_general && args.len() == 1 {
            self.emit_expr(&args[0], slot_types);
            self.ins(&format!("bl {}", target_sym));
            if ret_is_i32 {
                self.ins("sxtw x0, w0");
            }
            return;
        }

        // Fast path 2: all args after args[0] are simple atoms (LoadLocal/literals) — zero stack traffic!
        // Because any function containing a Call is non-leaf, all reg-allocated locals live in x19..x28 / d8..d15,
        // completely disjoint from x0..x7 / d0..d7!
        if !force_general && self.opt_enabled && !args.is_empty() && args[1..].iter().all(Self::is_direct_call_arg) {
            self.emit_expr(&args[0], slot_types);
            let (mut int_idx, mut flt_idx) = if args[0].ty == Type::Float {
                (0usize, 1usize)
            } else {
                (1usize, 0usize)
            };
            for arg in &args[1..] {
                if arg.ty == Type::Float {
                    self.emit_direct_arg_into(arg, true, flt_idx);
                    flt_idx += 1;
                } else {
                    self.emit_direct_arg_into(arg, false, int_idx);
                    int_idx += 1;
                }
            }
            self.ins(&format!("bl {}", target_sym));
            if ret_is_i32 {
                self.ins("sxtw x0, w0");
            }
            return;
        }

        let mut reg_plan = Vec::with_capacity(args.len());
        let (mut int_idx, mut flt_idx) = if sret_rel.is_some() { (1usize, 0usize) } else { (0usize, 0usize) };
        for arg in args {
            self.emit_expr(arg, slot_types);
            if arg.ty == Type::Float {
                self.ins("str d0, [sp, #-16]!");
                reg_plan.push((true, flt_idx));
                flt_idx += 1;
            } else {
                self.ins("str x0, [sp, #-16]!");
                reg_plan.push((false, int_idx));
                int_idx += 1;
            }
        }
        for &(is_flt, idx) in reg_plan.iter().rev() {
            self.ins(&format!(
                "ldr {}{}, [sp], #16",
                if is_flt { "d" } else { "x" },
                idx
            ));
        }
        if let Some(rel) = sret_rel {
            let off = self.cur_extra_base + rel as i64;
            self.emit_frame_addr("x0", off);
        }
        self.ins(&format!("bl {}", target_sym));
        if ret_is_i32 {
            self.ins("sxtw x0, w0");
        }
    }

    fn emit_call_indirect(&mut self, callee: &TExpr, args: &[TExpr], slot_types: &[Type]) {
        // Evaluate callee once and keep its address beneath the staged arguments.
        self.emit_expr(callee, slot_types);
        self.ins("str x0, [sp, #-16]!");
        let mut reg_plan = Vec::with_capacity(args.len());
        let (mut int_idx, mut flt_idx) = (0usize, 0usize);
        for arg in args {
            self.emit_expr(arg, slot_types);
            if arg.ty == Type::Float {
                self.ins("str d0, [sp, #-16]!");
                reg_plan.push((true, flt_idx));
                flt_idx += 1;
            } else {
                self.ins("str x0, [sp, #-16]!");
                reg_plan.push((false, int_idx));
                int_idx += 1;
            }
        }
        for &(is_flt, idx) in reg_plan.iter().rev() {
            self.ins(&format!(
                "ldr {}{}, [sp], #16",
                if is_flt { "d" } else { "x" },
                idx
            ));
        }
        self.ins("ldr x16, [sp], #16");
        self.ins("blr x16");
    }

    fn emit_float_op(&mut self, op: BinOp, lreg: &str, rreg: &str) {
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
        match &expr.kind {
            TExprKind::LoadLocal(_) | TExprKind::FloatLit(_) => true,
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty: Type::Float,
            } => *offset % 8 == 0 && *offset <= 32760 && Self::is_simple_int_atom(base),
            TExprKind::IndexLoad {
                base,
                index,
                elem_ty: Type::Float,
                check_bounds: false,
                ..
            } => self.can_resolve_base_and_idx(base, index),
            _ => false,
        }
    }

    fn emit_binary(
        &mut self,
        op: BinOp,
        lhs: &TExpr,
        rhs: &TExpr,
        check_div_zero: bool,
        slot_types: &[Type],
    ) {
        if op == BinOp::And {
            let end_lbl = self.next_label("and_end");
            self.emit_expr(lhs, slot_types);
            self.ins(&format!("cbz x0, {}", end_lbl));
            self.emit_expr(rhs, slot_types);
            self.line(&format!("{}:", end_lbl));
            return;
        }
        if op == BinOp::Or {
            let end_lbl = self.next_label("or_end");
            self.emit_expr(lhs, slot_types);
            self.ins(&format!("cbnz x0, {}", end_lbl));
            self.emit_expr(rhs, slot_types);
            self.line(&format!("{}:", end_lbl));
            return;
        }

        if lhs.ty == Type::Float {
            if self.opt_enabled {
                // Fast path F1: RHS is simple (LoadLocal, FloatLit, FieldLoad, IndexLoad) — ZERO stack traffic!
                if self.is_simple_flt_expr(rhs) {
                    let lreg = if matches!(lhs.kind, TExprKind::LoadLocal(_)) {
                        self.resolve_simple_flt(lhs, "d0").unwrap()
                    } else {
                        self.emit_expr(lhs, slot_types);
                        "d0".to_string()
                    };
                    let rreg = self.resolve_simple_flt(rhs, "d1").unwrap();
                    self.emit_float_op(op, &lreg, &rreg);
                    return;
                }
                // Fast path F2: LHS is local/literal and RHS is complex (even contains a call like `exp(-x)`!)
                // Locals cannot be mutated by calls, so evaluating RHS first is 100% safe and avoids stack spill!
                if matches!(lhs.kind, TExprKind::LoadLocal(_) | TExprKind::FloatLit(_)) {
                    self.emit_expr(rhs, slot_types);
                    let lreg = self.resolve_simple_flt(lhs, "d1").unwrap();
                    self.emit_float_op(op, &lreg, "d0");
                    return;
                }
            }

            self.emit_expr(lhs, slot_types);
            self.ins("str d0, [sp, #-16]!");
            self.emit_expr(rhs, slot_types);
            self.ins("ldr d1, [sp], #16");
            self.emit_float_op(op, "d1", "d0");
            return;
        }

        // Fast paths for integer / enum / ptr / bool ops (zero stack push/pop!)
        if lhs.ty == Type::Int
            || matches!(
                op,
                BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte
            ) && lhs.ty != Type::Str
        {
            if let TExprKind::IntLit(imm) = rhs.kind {
                let lreg = if self.opt_enabled {
                    if let Some(r) = self.resolve_int_atom(lhs, "x0") {
                        Some(r)
                    } else {
                        None
                    }
                } else {
                    None
                };

                let handled = match op {
                    BinOp::Add if lhs.ty == Type::Int && (0..=4095).contains(&imm) => {
                        let lr = lreg.unwrap_or_else(|| {
                            self.emit_expr(lhs, slot_types);
                            "x0".to_string()
                        });
                        self.ins(&format!("add x0, {}, #{}", lr, imm));
                        true
                    }
                    BinOp::Sub if lhs.ty == Type::Int && (0..=4095).contains(&imm) => {
                        let lr = lreg.unwrap_or_else(|| {
                            self.emit_expr(lhs, slot_types);
                            "x0".to_string()
                        });
                        self.ins(&format!("sub x0, {}, #{}", lr, imm));
                        true
                    }
                    BinOp::Mul
                        if lhs.ty == Type::Int
                            && self.opt_enabled
                            && imm > 2
                            && (((imm + 1) as u64).is_power_of_two()
                                || ((imm - 1) as u64).is_power_of_two()) =>
                    {
                        let lr = lreg.unwrap_or_else(|| {
                            self.emit_expr(lhs, slot_types);
                            "x0".to_string()
                        });
                        if ((imm - 1) as u64).is_power_of_two() {
                            let sh = ((imm - 1) as u64).trailing_zeros();
                            self.ins(&format!("add x0, {}, {}, lsl #{}", lr, lr, sh));
                        } else {
                            let sh = ((imm + 1) as u64).trailing_zeros();
                            self.ins(&format!("lsl x9, {}, #{}", lr, sh));
                            self.ins(&format!("sub x0, x9, {}", lr));
                        }
                        true
                    }
                    BinOp::Shl if lhs.ty == Type::Int && (0..64).contains(&imm) => {
                        let lr = lreg.unwrap_or_else(|| {
                            self.emit_expr(lhs, slot_types);
                            "x0".to_string()
                        });
                        self.ins(&format!("lsl x0, {}, #{}", lr, imm));
                        true
                    }
                    BinOp::Shr if lhs.ty == Type::Int && (0..64).contains(&imm) => {
                        let lr = lreg.unwrap_or_else(|| {
                            self.emit_expr(lhs, slot_types);
                            "x0".to_string()
                        });
                        self.ins(&format!("asr x0, {}, #{}", lr, imm));
                        true
                    }
                    BinOp::BitAnd
                        if lhs.ty == Type::Int
                            && self.opt_enabled
                            && Self::is_arm64_bitmask_imm(imm) =>
                    {
                        let lr = lreg.unwrap_or_else(|| {
                            self.emit_expr(lhs, slot_types);
                            "x0".to_string()
                        });
                        self.ins(&format!("and x0, {}, #{}", lr, imm));
                        true
                    }
                    BinOp::BitOr
                        if lhs.ty == Type::Int
                            && self.opt_enabled
                            && Self::is_arm64_bitmask_imm(imm) =>
                    {
                        let lr = lreg.unwrap_or_else(|| {
                            self.emit_expr(lhs, slot_types);
                            "x0".to_string()
                        });
                        self.ins(&format!("orr x0, {}, #{}", lr, imm));
                        true
                    }
                    BinOp::BitXor
                        if lhs.ty == Type::Int
                            && self.opt_enabled
                            && Self::is_arm64_bitmask_imm(imm) =>
                    {
                        let lr = lreg.unwrap_or_else(|| {
                            self.emit_expr(lhs, slot_types);
                            "x0".to_string()
                        });
                        self.ins(&format!("eor x0, {}, #{}", lr, imm));
                        true
                    }
                    BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte
                        if (0..=4095).contains(&imm) =>
                    {
                        let lr = lreg.unwrap_or_else(|| {
                            self.emit_expr(lhs, slot_types);
                            "x0".to_string()
                        });
                        self.ins(&format!("cmp {}, #{}", lr, imm));
                        let cond = match op {
                            BinOp::Eq => "eq",
                            BinOp::Neq => "ne",
                            BinOp::Lt => "lt",
                            BinOp::Lte => "le",
                            BinOp::Gt => "gt",
                            BinOp::Gte => "ge",
                            _ => unreachable!(),
                        };
                        self.ins(&format!("cset x0, {}", cond));
                        true
                    }
                    _ => false,
                };
                if handled {
                    return;
                }
            }

            // Fast path 2: RHS is a simple integer expression (LoadLocal, IntLit, `a >> 3`, `row + j`, etc.)
            if lhs.ty == Type::Int && self.opt_enabled && Self::is_simple_int_expr(rhs) {
                if !matches!(op, BinOp::Div | BinOp::Mod) || !check_div_zero {
                    let lreg = if let Some(r) = self.resolve_int_atom(lhs, "x0") {
                        r
                    } else {
                        self.emit_expr(lhs, slot_types);
                        "x0".to_string()
                    };
                    let rreg = self.resolve_simple_int(rhs, "x1", "x2").unwrap();
                    self.emit_int_binop_regs(op, &lreg, &rreg, &lhs.ty);
                    return;
                }
            }

            // Fast path 3: LHS is local/literal and RHS is complex (even contains a Call!)
            if lhs.ty == Type::Int
                && self.opt_enabled
                && Self::is_simple_int_atom(lhs)
                && !matches!(op, BinOp::Div | BinOp::Mod)
            {
                self.emit_expr(rhs, slot_types);
                let lreg = self.resolve_int_atom(lhs, "x1").unwrap();
                self.emit_int_binop_regs(op, &lreg, "x0", &lhs.ty);
                return;
            }
        }

        // General fallback with stack spill
        self.emit_expr(lhs, slot_types);
        self.ins("str x0, [sp, #-16]!");
        self.emit_expr(rhs, slot_types);
        self.ins("ldr x1, [sp], #16");

        if lhs.ty == Type::Str && rhs.ty == Type::Str && matches!(op, BinOp::Eq | BinOp::Neq) {
            self.ins("bl _strcmp");
            self.ins("cmp w0, #0");
            self.ins(if op == BinOp::Eq {
                "cset x0, eq"
            } else {
                "cset x0, ne"
            });
            return;
        }

        if check_div_zero && matches!(op, BinOp::Div | BinOp::Mod) {
            let ok_lbl = self.next_label("div_ok");
            self.ins(&format!("cbnz x0, {}", ok_lbl));
            self.emit_trap_with_message("division by zero");
            self.line(&format!("{}:", ok_lbl));
        }

        self.emit_int_binop_regs(op, "x1", "x0", &lhs.ty);
    }

    fn emit_int_binop_regs(&mut self, op: BinOp, lreg: &str, rreg: &str, lhs_ty: &Type) {
        match op {
            BinOp::Add => self.ins(&format!("add x0, {}, {}", lreg, rreg)),
            BinOp::Sub => self.ins(&format!("sub x0, {}, {}", lreg, rreg)),
            BinOp::Mul => self.ins(&format!("mul x0, {}, {}", lreg, rreg)),
            BinOp::Div => self.ins(&format!("sdiv x0, {}, {}", lreg, rreg)),
            BinOp::Mod => {
                self.ins(&format!("sdiv x2, {}, {}", lreg, rreg));
                self.ins(&format!("msub x0, x2, {}, {}", rreg, lreg));
            }
            BinOp::BitAnd => self.ins(&format!("and x0, {}, {}", lreg, rreg)),
            BinOp::BitOr => self.ins(&format!("orr x0, {}, {}", lreg, rreg)),
            BinOp::BitXor => self.ins(&format!("eor x0, {}, {}", lreg, rreg)),
            BinOp::Shl => self.ins(&format!("lsl x0, {}, {}", lreg, rreg)),
            BinOp::Shr => {
                let mnem = if *lhs_ty == Type::U8 { "lsr" } else { "asr" };
                self.ins(&format!("{} x0, {}, {}", mnem, lreg, rreg));
            }
            BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte => {
                self.ins(&format!("cmp {}, {}", lreg, rreg));
                let cond = match op {
                    BinOp::Eq => "eq",
                    BinOp::Neq => "ne",
                    BinOp::Lt => "lt",
                    BinOp::Lte => "le",
                    BinOp::Gt => "gt",
                    BinOp::Gte => "ge",
                    _ => unreachable!(),
                };
                self.ins(&format!("cset x0, {}", cond));
            }
            BinOp::And | BinOp::Or => unreachable!(),
        }

        if *lhs_ty == Type::U8
            && matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Shl
                    | BinOp::Shr
            )
        {
            self.ins("and x0, x0, #255");
        }
    }

    fn emit_print(&mut self, newline: bool, args: &[TExpr], slot_types: &[Type]) {
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.ins("mov x0, #32");
                self.ins("bl _putchar");
            }
            self.emit_expr(arg, slot_types);
            match arg.ty {
                Type::Int | Type::U8 | Type::Enum(_, _) => {
                    self.uses_fmt_int = true;
                    self.ins("sub sp, sp, #16");
                    self.ins("str x0, [sp]");
                    self.ins("adrp x0, Lqed_fmt_int@PAGE");
                    self.ins("add x0, x0, Lqed_fmt_int@PAGEOFF");
                    self.ins("bl _printf");
                    self.ins("add sp, sp, #16");
                }
                Type::Float => {
                    self.uses_fmt_flt = true;
                    self.ins("sub sp, sp, #16");
                    self.ins("str d0, [sp]");
                    self.ins("adrp x0, Lqed_fmt_flt@PAGE");
                    self.ins("add x0, x0, Lqed_fmt_flt@PAGEOFF");
                    self.ins("bl _printf");
                    self.ins("add sp, sp, #16");
                }
                Type::Str => {
                    self.uses_fmt_str = true;
                    self.ins("sub sp, sp, #16");
                    self.ins("str x0, [sp]");
                    self.ins("adrp x0, Lqed_fmt_str@PAGE");
                    self.ins("add x0, x0, Lqed_fmt_str@PAGEOFF");
                    self.ins("bl _printf");
                    self.ins("add sp, sp, #16");
                }
                Type::Ptr | Type::Pointer(_) | Type::Slice(_) | Type::Fn { .. } | Type::Null => {
                    self.uses_fmt_ptr = true;
                    self.ins("sub sp, sp, #16");
                    self.ins("str x0, [sp]");
                    self.ins("adrp x0, Lqed_fmt_ptr@PAGE");
                    self.ins("add x0, x0, Lqed_fmt_ptr@PAGEOFF");
                    self.ins("bl _printf");
                    self.ins("add sp, sp, #16");
                }
                Type::Bool => {
                    self.uses_fmt_str = true;
                    self.uses_bool_strs = true;
                    self.ins("adrp x1, Lqed_true@PAGE");
                    self.ins("add x1, x1, Lqed_true@PAGEOFF");
                    self.ins("adrp x2, Lqed_false@PAGE");
                    self.ins("add x2, x2, Lqed_false@PAGEOFF");
                    self.ins("cmp x0, #0");
                    self.ins("csel x1, x1, x2, ne");
                    self.ins("sub sp, sp, #16");
                    self.ins("str x1, [sp]");
                    self.ins("adrp x0, Lqed_fmt_str@PAGE");
                    self.ins("add x0, x0, Lqed_fmt_str@PAGEOFF");
                    self.ins("bl _printf");
                    self.ins("add sp, sp, #16");
                }
                Type::Void | Type::CInt32 | Type::Struct(_, _) | Type::Generic(_, _, _) => {
                    unreachable!()
                }
            }
        }
        if newline {
            self.ins("mov x0, #10");
            self.ins("bl _putchar");
        }
    }
}
