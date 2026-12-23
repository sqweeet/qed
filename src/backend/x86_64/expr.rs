use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::asm::elf_sym;
use super::Codegen;

const SYSV_INT_REGS: [&str; 6] = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"];

impl Codegen {
    /// Evaluates expression: Float result in `xmm0`, all other results in `rax`.
    pub(super) fn emit_expr(&mut self, expr: &TExpr, slot_types: &[Type]) {
        match &expr.kind {
            TExprKind::IntLit(v) => self.emit_load_imm("rax", *v),
            TExprKind::EncodedInt(enc) => self.emit_encoded_int(*enc),
            TExprKind::FloatLit(v) => self.emit_load_flt_imm("xmm0", *v),
            TExprKind::BoolLit(b) => self.ins(if *b { "mov eax, 1" } else { "xor eax, eax" }),
            TExprKind::NullLit => self.ins("xor eax, eax"),
            TExprKind::StrLit(s) => {
                let lbl = self.intern_string(s);
                self.ins(&format!("lea rax, [rip + {}]", lbl));
            }
            TExprKind::EncryptedStr { bytes, key, step } => {
                self.emit_encrypted_str(bytes, *key, *step);
            }
            TExprKind::LoadLocal(slot) => {
                if slot_types
                    .get(*slot)
                    .map(|t| t.is_value_aggregate(&self.layouts))
                    .unwrap_or(false)
                {
                    self.emit_struct_slot_addr(*slot, "rax");
                } else if slot_types.get(*slot) == Some(&Type::Float) {
                    self.emit_load_local_flt(*slot, "xmm0");
                } else {
                    self.emit_load_local_int(*slot, "rax");
                }
            }
            TExprKind::Unary { op, expr: inner } => {
                self.emit_expr(inner, slot_types);
                match op {
                    UnaryOp::Neg => {
                        if inner.ty == Type::Float {
                            self.ins("movabs r10, -9223372036854775808");
                            self.ins("movq xmm1, r10");
                            self.ins("xorpd xmm0, xmm1");
                        } else {
                            self.ins("neg rax");
                        }
                    }
                    UnaryOp::Not => self.ins("xor rax, 1"),
                    UnaryOp::BitNot => {
                        self.ins("not rax");
                        if inner.ty == Type::U8 {
                            self.ins("and rax, 255");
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
                    (Type::Int | Type::U8, Type::Float) => self.ins("cvtsi2sd xmm0, rax"),
                    (Type::Float, Type::Int) => self.ins("cvttsd2si rax, xmm0"),
                    (Type::Float, Type::U8) => {
                        self.ins("cvttsd2si rax, xmm0");
                        self.ins("and rax, 255");
                    }
                    (_, Type::U8) => self.ins("and rax, 255"),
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
                let clean = elf_sym(target_sym);
                self.ins(&format!("lea rax, [rip + {}]", clean));
            }
            TExprKind::CallIndirect { callee, args } => {
                let sret_rel = if expr.ty.is_value_aggregate(&self.layouts) {
                    self.cur_expr_scratch
                        .get(&(expr as *const TExpr as usize))
                        .map(|(r, _)| *r)
                } else {
                    None
                };
                self.emit_call_indirect(callee, args, slot_types, sret_rel);
                if expr.ty.is_value_aggregate(&self.layouts) {
                    self.emit_expr_scratch_addr(expr, "rax");
                }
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
                    self.emit_expr_scratch_addr(expr, "rax");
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
                    let stride = elem_ty.size_bytes_with(&self.layouts) as i64;
                    self.emit_expr(base, slot_types);
                    self.ins("sub rsp, 16");
                    self.ins("mov qword ptr [rsp], rax");
                    self.emit_expr(index, slot_types);
                    self.ins("mov rdx, qword ptr [rsp]");
                    self.ins("add rsp, 16");
                    if *is_slice {
                        if *check_bounds {
                            let ok_lbl = self.next_label("bnd_ok");
                            self.ins("mov r10, qword ptr [rdx + 8]");
                            self.ins("cmp rax, r10");
                            self.ins(&format!("jb {}", ok_lbl));
                            self.emit_trap_with_message("array index out of bounds");
                            self.line(&format!("{}:", ok_lbl));
                        }
                        self.ins("mov rdx, qword ptr [rdx]");
                    }
                    if stride == 1 {
                        // byte-sized aggregate is impossible, but harmless
                    } else if stride == 8 {
                        self.ins("shl rax, 3");
                    } else {
                        self.emit_load_imm("r10", stride);
                        self.ins("imul rax, r10");
                    }
                    self.ins("add rax, rdx");
                    return;
                }
                if self.opt_enabled && self.can_resolve_base_and_idx(base, index) {
                    let breg = self.resolve_simple_base(base, "rdx").unwrap();
                    let ireg = self.resolve_simple_int(index, "rcx", "r10").unwrap();
                    let base_ptr = if *is_slice {
                        if *check_bounds {
                            let ok_lbl = self.next_label("bnd_ok");
                            self.ins(&format!("mov r10, qword ptr [{} + 8]", breg));
                            self.ins(&format!("cmp {}, r10", ireg));
                            self.ins(&format!("jb {}", ok_lbl));
                            self.emit_trap_with_message("array index out of bounds");
                            self.line(&format!("{}:", ok_lbl));
                        }
                        self.ins(&format!("mov rdx, qword ptr [{}]", breg));
                        "rdx".to_string()
                    } else {
                        breg
                    };
                    if *elem_ty == Type::U8 {
                        self.ins(&format!("movzx rax, byte ptr [{} + {}]", base_ptr, ireg));
                    } else if *elem_ty == Type::Float {
                        self.ins(&format!("movsd xmm0, qword ptr [{} + {} * 8]", base_ptr, ireg));
                    } else {
                        self.ins(&format!("mov rax, qword ptr [{} + {} * 8]", base_ptr, ireg));
                    }
                    return;
                }

                self.emit_expr(base, slot_types);
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                self.emit_expr(index, slot_types);
                self.ins("mov rdx, qword ptr [rsp]");
                self.ins("add rsp, 16");
                if *is_slice {
                    if *check_bounds {
                        let ok_lbl = self.next_label("bnd_ok");
                        self.ins("mov r10, qword ptr [rdx + 8]");
                        self.ins("cmp rax, r10");
                        self.ins(&format!("jb {}", ok_lbl));
                        self.emit_trap_with_message("array index out of bounds");
                        self.line(&format!("{}:", ok_lbl));
                    }
                    self.ins("mov rdx, qword ptr [rdx]");
                }
                if *elem_ty == Type::U8 {
                    self.ins("movzx rax, byte ptr [rdx + rax]");
                } else if *elem_ty == Type::Float {
                    self.ins("movsd xmm0, qword ptr [rdx + rax * 8]");
                } else {
                    self.ins("mov rax, qword ptr [rdx + rax * 8]");
                }
            }
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty,
            } => {
                let breg = if self.opt_enabled {
                    if let Some(r) = self.resolve_int_atom(base, "rax") {
                        r
                    } else {
                        self.emit_expr(base, slot_types);
                        "rax".to_string()
                    }
                } else {
                    self.emit_expr(base, slot_types);
                    "rax".to_string()
                };
                if field_ty.is_value_aggregate(&self.layouts) {
                    if breg != "rax" {
                        self.ins(&format!("mov rax, {}", breg));
                    }
                    if *offset > 0 {
                        self.ins(&format!("add rax, {}", offset));
                    }
                    return;
                }
                if *field_ty == Type::Float {
                    self.ins(&format!("movsd xmm0, qword ptr [{} + {}]", breg, offset));
                } else {
                    self.ins(&format!("mov rax, qword ptr [{} + {}]", breg, offset));
                }
            }
            TExprKind::SliceLen { slice } => {
                let sreg = if self.opt_enabled {
                    if let Some(r) = self.resolve_int_atom(slice, "rax") {
                        r
                    } else {
                        self.emit_expr(slice, slot_types);
                        "rax".to_string()
                    }
                } else {
                    self.emit_expr(slice, slot_types);
                    "rax".to_string()
                };
                self.ins(&format!("mov rax, qword ptr [{} + 8]", sreg));
            }
            TExprKind::SlicePtr { slice } => {
                let sreg = if self.opt_enabled {
                    if let Some(r) = self.resolve_int_atom(slice, "rax") {
                        r
                    } else {
                        self.emit_expr(slice, slot_types);
                        "rax".to_string()
                    }
                } else {
                    self.emit_expr(slice, slot_types);
                    "rax".to_string()
                };
                self.ins(&format!("mov rax, qword ptr [{}]", sreg));
            }
            TExprKind::StrLen { expr: inner } => {
                self.emit_expr(inner, slot_types);
                self.ins("mov rdi, rax");
                self.ins("call strlen@PLT");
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
                    self.ins("test rax, rax");
                    self.ins(&format!("jns {}", ok_lbl));
                    self.emit_trap_with_message("negative allocation length");
                    self.line(&format!("{}:", ok_lbl));
                }
                let stride = elem_ty.size_bytes_with(&self.layouts);
                if let Some(a_slot) = arena_slot {
                    self.ins("mov rsi, rax");
                    if stride == 8 {
                        self.ins("shl rsi, 3");
                    }
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.ins("mov rdi, rax");
                    self.ins(&format!("mov rsi, {}", stride));
                    self.ins("call calloc@PLT");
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
                    self.ins("test rax, rax");
                    self.ins(&format!("jns {}", ok_lbl));
                    self.emit_trap_with_message("negative allocation length");
                    self.line(&format!("{}:", ok_lbl));
                }
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                let stride = elem_ty.size_bytes_with(&self.layouts);
                if let Some(a_slot) = arena_slot {
                    self.ins("mov rsi, rax");
                    if stride == 8 {
                        self.ins("shl rsi, 3");
                    }
                    self.emit_arena_alloc_call(*a_slot);
                    self.ins("sub rsp, 16");
                    self.ins("mov qword ptr [rsp], rax");
                    self.ins("mov esi, 16");
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.ins("mov rdi, rax");
                    self.ins(&format!("mov rsi, {}", stride));
                    self.ins("call calloc@PLT");
                    self.ins("sub rsp, 16");
                    self.ins("mov qword ptr [rsp], rax");
                    self.ins("mov edi, 1");
                    self.ins("mov esi, 16");
                    self.ins("call calloc@PLT");
                }
                self.ins("mov rcx, qword ptr [rsp]");
                self.ins("add rsp, 16");
                self.ins("mov rdx, qword ptr [rsp]");
                self.ins("add rsp, 16");
                self.ins("mov qword ptr [rax], rcx");
                self.ins("mov qword ptr [rax + 8], rdx");
            }
            TExprKind::ArrayLit {
                elem_ty,
                elems,
                arena_slot,
            } => {
                let n = elems.len() as i64;
                let stride = elem_ty.size_bytes_with(&self.layouts) as i64;
                if let Some(a_slot) = arena_slot {
                    self.emit_load_imm("rsi", (n.max(1)) * stride);
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.emit_load_imm("rdi", n.max(1));
                    self.ins(&format!("mov rsi, {}", stride));
                    self.ins("call calloc@PLT");
                }
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");

                for (i, e) in elems.iter().enumerate() {
                    self.emit_expr(e, slot_types);
                    let off = (i as i64) * stride;
                    if elem_ty.is_value_aggregate(&self.layouts) {
                        let size = elem_ty.size_bytes_with(&self.layouts);
                        self.ins("mov r11, qword ptr [rsp]");
                        if off > 0 {
                            self.ins(&format!("add r11, {}", off));
                        }
                        self.emit_copy_bytes_with("r11", "rax", size, "r10");
                    } else {
                        self.ins("mov rdx, qword ptr [rsp]");
                        if *elem_ty == Type::U8 {
                            self.ins(&format!("mov byte ptr [rdx + {}], al", off));
                        } else if *elem_ty == Type::Float {
                            self.ins(&format!("movsd qword ptr [rdx + {}], xmm0", off));
                        } else {
                            self.ins(&format!("mov qword ptr [rdx + {}], rax", off));
                        }
                    }
                }

                if let Some(a_slot) = arena_slot {
                    self.ins("mov esi, 16");
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.ins("mov edi, 1");
                    self.ins("mov esi, 16");
                    self.ins("call calloc@PLT");
                }
                self.ins("mov rcx, qword ptr [rsp]");
                self.ins("add rsp, 16");
                self.emit_load_imm("rdx", n);
                self.ins("mov qword ptr [rax], rcx");
                self.ins("mov qword ptr [rax + 8], rdx");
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
                        self.emit_expr_scratch_addr(expr, "r10");
                        if zoff > 0 {
                            self.ins(&format!("add r10, {}", zoff));
                        }
                        self.ins("mov qword ptr [r10], 0");
                        zoff += 8;
                    }
                    for (offset, fty, fexpr) in field_inits {
                        self.emit_expr(fexpr, slot_types);
                        if fty.is_value_aggregate(&self.layouts) {
                            let size = fty.size_bytes_with(&self.layouts);
                            self.emit_expr_scratch_addr(expr, "r11");
                            if *offset > 0 {
                                self.ins(&format!("add r11, {}", offset));
                            }
                            self.emit_copy_bytes_with("r11", "rax", size, "r10");
                        } else {
                            self.emit_expr_scratch_addr(expr, "r11");
                            if *offset > 0 {
                                self.ins(&format!("add r11, {}", offset));
                            }
                            if *fty == Type::Float {
                                self.ins("movsd qword ptr [r11], xmm0");
                            } else {
                                self.ins("mov qword ptr [r11], rax");
                            }
                        }
                    }
                    self.emit_expr_scratch_addr(expr, "rax");
                    return;
                }
                if let Some(a_slot) = arena_slot {
                    self.emit_load_imm("rsi", *size_bytes as i64);
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.ins("mov edi, 1");
                    self.emit_load_imm("rsi", *size_bytes as i64);
                    self.ins("call calloc@PLT");
                }
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                for (offset, fty, fexpr) in field_inits {
                    self.emit_expr(fexpr, slot_types);
                    if fty.is_value_aggregate(&self.layouts) {
                        let size = fty.size_bytes_with(&self.layouts);
                        self.ins("mov r11, qword ptr [rsp]");
                        if *offset > 0 {
                            self.ins(&format!("add r11, {}", offset));
                        }
                        self.emit_copy_bytes_with("r11", "rax", size, "r10");
                    } else {
                        self.ins("mov rdx, qword ptr [rsp]");
                        if *fty == Type::Float {
                            self.ins(&format!("movsd qword ptr [rdx + {}], xmm0", offset));
                        } else {
                            self.ins(&format!("mov qword ptr [rdx + {}], rax", offset));
                        }
                    }
                }
                self.ins("mov rax, qword ptr [rsp]");
                self.ins("add rsp, 16");
            }
            TExprKind::Move { slot } => {
                if slot_types
                    .get(*slot)
                    .map(|t| t.is_value_aggregate(&self.layouts))
                    .unwrap_or(false)
                {
                    self.emit_struct_slot_addr(*slot, "rax");
                } else if slot_types.get(*slot) == Some(&Type::Float) {
                    self.emit_load_local_flt(*slot, "xmm0");
                } else {
                    self.emit_load_local_int(*slot, "rax");
                }
            }
            TExprKind::BuiltinFree { ptr_expr, is_slice } => {
                self.emit_expr(ptr_expr, slot_types);
                if *is_slice {
                    let skip_lbl = self.next_label("free_skip");
                    self.ins("test rax, rax");
                    self.ins(&format!("jz {}", skip_lbl));
                    self.ins("sub rsp, 16");
                    self.ins("mov qword ptr [rsp], rax");
                    self.ins("mov rdi, qword ptr [rax]");
                    self.ins("call free@PLT");
                    self.ins("mov rdi, qword ptr [rsp]");
                    self.ins("add rsp, 16");
                    self.ins("call free@PLT");
                    self.line(&format!("{}:", skip_lbl));
                } else {
                    self.ins("mov rdi, rax");
                    self.ins("call free@PLT");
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
        if is_flt {
            let xmm = format!("xmm{}", idx);
            match &arg.kind {
                TExprKind::FloatLit(v) => self.emit_load_flt_imm(&xmm, *v),
                TExprKind::LoadLocal(slot) => self.emit_load_local_flt(*slot, &xmm),
                _ => unreachable!(),
            }
        } else {
            let reg = SYSV_INT_REGS[idx];
            match &arg.kind {
                TExprKind::IntLit(v) => self.emit_load_imm(reg, *v),
                TExprKind::BoolLit(b) => self.emit_load_imm(reg, if *b { 1 } else { 0 }),
                TExprKind::NullLit => self.emit_load_imm(reg, 0),
                TExprKind::StrLit(s) => {
                    let lbl = self.intern_string(s);
                    self.ins(&format!("lea {}, [rip + {}]", reg, lbl));
                }
                TExprKind::LoadLocal(slot) => self.emit_load_local_int(*slot, reg),
                _ => unreachable!(),
            }
        }
    }

    fn emit_call_target(&mut self, target_sym: &str) {
        let clean_sym = elf_sym(target_sym);
        if self.defined_syms.contains(&clean_sym) {
            self.ins(&format!("call {}", clean_sym));
        } else {
            self.ins(&format!("call {}@PLT", clean_sym));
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

        let has_vs_arg = args
            .iter()
            .any(|a| a.ty.is_value_aggregate(&self.layouts));
        let force_general = sret_rel.is_some() || has_vs_arg;

        if !force_general && args.is_empty() {
            self.emit_call_target(target_sym);
            if ret_is_i32 {
                self.ins("movsxd rax, eax");
            }
            return;
        }

        if !force_general && args.len() == 1 {
            self.emit_expr(&args[0], slot_types);
            if args[0].ty != Type::Float {
                self.ins("mov rdi, rax");
            }
            self.emit_call_target(target_sym);
            if ret_is_i32 {
                self.ins("movsxd rax, eax");
            }
            return;
        }

        let n_int_args = args.iter().filter(|a| a.ty != Type::Float).count();
        let n_flt_args = args.iter().filter(|a| a.ty == Type::Float).count();
        if !force_general
            && self.opt_enabled
            && n_int_args <= 6
            && n_flt_args <= 8
            && args[1..].iter().all(Self::is_direct_call_arg)
        {
            self.emit_expr(&args[0], slot_types);
            let (mut int_idx, mut flt_idx) = if args[0].ty == Type::Float {
                (0usize, 1usize)
            } else {
                self.ins("mov rdi, rax");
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
            self.emit_call_target(target_sym);
            if ret_is_i32 {
                self.ins("movsxd rax, eax");
            }
            return;
        }

        enum ArgLoc {
            IntReg(usize),
            FltReg(usize),
            StackArg(usize),
        }

        let mut plan = Vec::with_capacity(args.len());
        let (mut int_idx, mut flt_idx, mut stack_idx) = if sret_rel.is_some() {
            (1usize, 0usize, 0usize)
        } else {
            (0usize, 0usize, 0usize)
        };
        for arg in args {
            self.emit_expr(arg, slot_types);
            self.ins("sub rsp, 16");
            if arg.ty == Type::Float {
                self.ins("movsd qword ptr [rsp], xmm0");
                plan.push(ArgLoc::FltReg(flt_idx));
                flt_idx += 1;
            } else {
                self.ins("mov qword ptr [rsp], rax");
                if int_idx < 6 {
                    plan.push(ArgLoc::IntReg(int_idx));
                    int_idx += 1;
                } else {
                    plan.push(ArgLoc::StackArg(stack_idx));
                    stack_idx += 1;
                }
            }
        }

        let overflow_bytes = if stack_idx > 0 {
            ((stack_idx * 8 + 15) / 16) * 16
        } else {
            0
        };

        let mut spilled_slots: [bool; 2] = [false, false];
        for loc in plan.iter().rev() {
            match *loc {
                ArgLoc::FltReg(i) => {
                    self.ins(&format!("movsd xmm{}, qword ptr [rsp]", i));
                    self.ins("add rsp, 16");
                }
                ArgLoc::IntReg(i) => {
                    self.ins(&format!("mov {}, qword ptr [rsp]", SYSV_INT_REGS[i]));
                    self.ins("add rsp, 16");
                }
                ArgLoc::StackArg(s_idx) => {
                    let reg = if s_idx == 0 { "r10" } else { "r11" };
                    self.ins(&format!("mov {}, qword ptr [rsp]", reg));
                    self.ins("add rsp, 16");
                    if s_idx < 2 {
                        spilled_slots[s_idx] = true;
                    }
                }
            }
        }

        if overflow_bytes > 0 {
            self.ins(&format!("sub rsp, {}", overflow_bytes));
            if spilled_slots[0] {
                self.ins("mov qword ptr [rsp], r10");
            }
            if spilled_slots[1] {
                self.ins("mov qword ptr [rsp + 8], r11");
            }
        }
        if let Some(rel) = sret_rel {
            let off = self.cur_extra_base + rel as i64;
            self.emit_rbp_addr("rdi", off);
        }

        self.emit_call_target(target_sym);

        if overflow_bytes > 0 {
            self.ins(&format!("add rsp, {}", overflow_bytes));
        }
        if ret_is_i32 {
            self.ins("movsxd rax, eax");
        }
    }

    fn emit_call_indirect(
        &mut self,
        callee: &TExpr,
        args: &[TExpr],
        slot_types: &[Type],
        sret_rel: Option<usize>,
    ) {
        enum ArgLoc {
            IntReg(usize),
            FltReg(usize),
            StackArg(usize),
        }
        self.emit_expr(callee, slot_types);
        self.ins("sub rsp, 16");
        self.ins("mov qword ptr [rsp], rax");
        let mut plan = Vec::with_capacity(args.len());
        let (mut int_idx, mut flt_idx, mut stack_idx) = if sret_rel.is_some() {
            (1usize, 0usize, 0usize)
        } else {
            (0usize, 0usize, 0usize)
        };
        for arg in args {
            self.emit_expr(arg, slot_types);
            self.ins("sub rsp, 16");
            if arg.ty == Type::Float {
                self.ins("movsd qword ptr [rsp], xmm0");
                plan.push(ArgLoc::FltReg(flt_idx));
                flt_idx += 1;
            } else {
                self.ins("mov qword ptr [rsp], rax");
                if int_idx < 6 {
                    plan.push(ArgLoc::IntReg(int_idx));
                    int_idx += 1;
                } else {
                    plan.push(ArgLoc::StackArg(stack_idx));
                    stack_idx += 1;
                }
            }
        }
        let overflow_bytes = if stack_idx > 0 {
            ((stack_idx * 8 + 15) / 16) * 16
        } else {
            0
        };
        let mut spilled_slots: [bool; 2] = [false, false];
        for loc in plan.iter().rev() {
            match *loc {
                ArgLoc::FltReg(i) => {
                    self.ins(&format!("movsd xmm{}, qword ptr [rsp]", i));
                    self.ins("add rsp, 16");
                }
                ArgLoc::IntReg(i) => {
                    self.ins(&format!("mov {}, qword ptr [rsp]", SYSV_INT_REGS[i]));
                    self.ins("add rsp, 16");
                }
                ArgLoc::StackArg(s_idx) => {
                    let reg = if s_idx == 0 { "r10" } else { "r11" };
                    self.ins(&format!("mov {}, qword ptr [rsp]", reg));
                    self.ins("add rsp, 16");
                    if s_idx < 2 {
                        spilled_slots[s_idx] = true;
                    }
                }
            }
        }
        self.ins("mov rax, qword ptr [rsp]");
        self.ins("add rsp, 16");
        if overflow_bytes > 0 {
            self.ins(&format!("sub rsp, {}", overflow_bytes));
            if spilled_slots[0] {
                self.ins("mov qword ptr [rsp], r10");
            }
            if spilled_slots[1] {
                self.ins("mov qword ptr [rsp + 8], r11");
            }
        }
        if let Some(rel) = sret_rel {
            let off = self.cur_extra_base + rel as i64;
            self.emit_rbp_addr("rdi", off);
        }
        self.ins("call rax");
        if overflow_bytes > 0 {
            self.ins(&format!("add rsp, {}", overflow_bytes));
        }
    }

    fn emit_float_op_xmm0(&mut self, op: BinOp, rhs_xmm: &str) {
        match op {
            BinOp::Add => self.ins(&format!("addsd xmm0, {}", rhs_xmm)),
            BinOp::Sub => self.ins(&format!("subsd xmm0, {}", rhs_xmm)),
            BinOp::Mul => self.ins(&format!("mulsd xmm0, {}", rhs_xmm)),
            BinOp::Div => self.ins(&format!("divsd xmm0, {}", rhs_xmm)),
            BinOp::Eq => { self.ins(&format!("ucomisd xmm0, {}", rhs_xmm)); self.ins("sete al"); self.ins("movzx rax, al"); }
            BinOp::Neq => { self.ins(&format!("ucomisd xmm0, {}", rhs_xmm)); self.ins("setne al"); self.ins("movzx rax, al"); }
            BinOp::Lt => { self.ins(&format!("ucomisd xmm0, {}", rhs_xmm)); self.ins("setb al"); self.ins("movzx rax, al"); }
            BinOp::Lte => { self.ins(&format!("ucomisd xmm0, {}", rhs_xmm)); self.ins("setbe al"); self.ins("movzx rax, al"); }
            BinOp::Gt => { self.ins(&format!("ucomisd xmm0, {}", rhs_xmm)); self.ins("seta al"); self.ins("movzx rax, al"); }
            BinOp::Gte => { self.ins(&format!("ucomisd xmm0, {}", rhs_xmm)); self.ins("setae al"); self.ins("movzx rax, al"); }
            _ => unreachable!(),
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
            self.ins("test rax, rax");
            self.ins(&format!("jz {}", end_lbl));
            self.emit_expr(rhs, slot_types);
            self.line(&format!("{}:", end_lbl));
            return;
        }
        if op == BinOp::Or {
            let end_lbl = self.next_label("or_end");
            self.emit_expr(lhs, slot_types);
            self.ins("test rax, rax");
            self.ins(&format!("jnz {}", end_lbl));
            self.emit_expr(rhs, slot_types);
            self.line(&format!("{}:", end_lbl));
            return;
        }

        if lhs.ty == Type::Float {
            if self.opt_enabled {
                if self.is_simple_flt_expr(rhs) {
                    self.emit_expr(lhs, slot_types);
                    let rreg = self.resolve_simple_flt(rhs, "xmm1").unwrap();
                    self.emit_float_op_xmm0(op, &rreg);
                    return;
                }
                if matches!(lhs.kind, TExprKind::LoadLocal(_) | TExprKind::FloatLit(_)) {
                    self.emit_expr(rhs, slot_types);
                    let lreg = self.resolve_simple_flt(lhs, "xmm1").unwrap();
                    if lreg != "xmm1" {
                        self.ins(&format!("movapd xmm1, {}", lreg));
                    }
                    // lhs in xmm1, rhs in xmm0
                    match op {
                        BinOp::Add => { self.ins("addsd xmm0, xmm1"); }
                        BinOp::Mul => { self.ins("mulsd xmm0, xmm1"); }
                        BinOp::Sub => { self.ins("subsd xmm1, xmm0"); self.ins("movapd xmm0, xmm1"); }
                        BinOp::Div => { self.ins("divsd xmm1, xmm0"); self.ins("movapd xmm0, xmm1"); }
                        BinOp::Eq => { self.ins("ucomisd xmm1, xmm0"); self.ins("sete al"); self.ins("movzx rax, al"); }
                        BinOp::Neq => { self.ins("ucomisd xmm1, xmm0"); self.ins("setne al"); self.ins("movzx rax, al"); }
                        BinOp::Lt => { self.ins("ucomisd xmm1, xmm0"); self.ins("setb al"); self.ins("movzx rax, al"); }
                        BinOp::Lte => { self.ins("ucomisd xmm1, xmm0"); self.ins("setbe al"); self.ins("movzx rax, al"); }
                        BinOp::Gt => { self.ins("ucomisd xmm1, xmm0"); self.ins("seta al"); self.ins("movzx rax, al"); }
                        BinOp::Gte => { self.ins("ucomisd xmm1, xmm0"); self.ins("setae al"); self.ins("movzx rax, al"); }
                        _ => unreachable!(),
                    }
                    return;
                }
            }

            self.emit_expr(lhs, slot_types);
            self.ins("sub rsp, 16");
            self.ins("movsd qword ptr [rsp], xmm0");
            self.emit_expr(rhs, slot_types);
            self.ins("movsd xmm1, qword ptr [rsp]");
            self.ins("add rsp, 16");
            match op {
                BinOp::Add => { self.ins("addsd xmm1, xmm0"); self.ins("movapd xmm0, xmm1"); }
                BinOp::Sub => { self.ins("subsd xmm1, xmm0"); self.ins("movapd xmm0, xmm1"); }
                BinOp::Mul => { self.ins("mulsd xmm1, xmm0"); self.ins("movapd xmm0, xmm1"); }
                BinOp::Div => { self.ins("divsd xmm1, xmm0"); self.ins("movapd xmm0, xmm1"); }
                BinOp::Eq => { self.ins("ucomisd xmm1, xmm0"); self.ins("sete al"); self.ins("movzx rax, al"); }
                BinOp::Neq => { self.ins("ucomisd xmm1, xmm0"); self.ins("setne al"); self.ins("movzx rax, al"); }
                BinOp::Lt => { self.ins("ucomisd xmm1, xmm0"); self.ins("setb al"); self.ins("movzx rax, al"); }
                BinOp::Lte => { self.ins("ucomisd xmm1, xmm0"); self.ins("setbe al"); self.ins("movzx rax, al"); }
                BinOp::Gt => { self.ins("ucomisd xmm1, xmm0"); self.ins("seta al"); self.ins("movzx rax, al"); }
                BinOp::Gte => { self.ins("ucomisd xmm1, xmm0"); self.ins("setae al"); self.ins("movzx rax, al"); }
                _ => unreachable!(),
            }
            return;
        }

        if lhs.ty == Type::Int {
            if let TExprKind::IntLit(imm) = rhs.kind {
                if (i32::MIN as i64..=i32::MAX as i64).contains(&imm) {
                    match op {
                        BinOp::Add => { self.emit_expr(lhs, slot_types); self.ins(&format!("add rax, {}", imm)); return; }
                        BinOp::Sub => { self.emit_expr(lhs, slot_types); self.ins(&format!("sub rax, {}", imm)); return; }
                        BinOp::Mul => { self.emit_expr(lhs, slot_types); self.ins(&format!("imul rax, rax, {}", imm)); return; }
                        BinOp::BitAnd => { self.emit_expr(lhs, slot_types); self.ins(&format!("and rax, {}", imm)); return; }
                        BinOp::BitOr => { self.emit_expr(lhs, slot_types); self.ins(&format!("or rax, {}", imm)); return; }
                        BinOp::BitXor => { self.emit_expr(lhs, slot_types); self.ins(&format!("xor rax, {}", imm)); return; }
                        BinOp::Shl if (0..64).contains(&imm) => { self.emit_expr(lhs, slot_types); self.ins(&format!("shl rax, {}", imm)); return; }
                        BinOp::Shr if (0..64).contains(&imm) => { self.emit_expr(lhs, slot_types); self.ins(&format!("sar rax, {}", imm)); return; }
                        BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte => {
                            self.emit_expr(lhs, slot_types);
                            self.ins(&format!("cmp rax, {}", imm));
                            let set = match op {
                                BinOp::Eq => "sete",
                                BinOp::Neq => "setne",
                                BinOp::Lt => "setl",
                                BinOp::Lte => "setle",
                                BinOp::Gt => "setg",
                                BinOp::Gte => "setge",
                                _ => unreachable!(),
                            };
                            self.ins(&format!("{} al", set));
                            self.ins("movzx rax, al");
                            return;
                        }
                        _ => {}
                    }
                }
            }
            if self.opt_enabled && Self::is_simple_int_expr(rhs) {
                if matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor
                        | BinOp::Eq
                        | BinOp::Neq
                        | BinOp::Lt
                        | BinOp::Lte
                        | BinOp::Gt
                        | BinOp::Gte
                ) {
                    self.emit_expr(lhs, slot_types);
                    let rreg = self.resolve_simple_int(rhs, "rcx", "r10").unwrap();
                    match op {
                        BinOp::Add => self.ins(&format!("add rax, {}", rreg)),
                        BinOp::Sub => self.ins(&format!("sub rax, {}", rreg)),
                        BinOp::Mul => self.ins(&format!("imul rax, {}", rreg)),
                        BinOp::BitAnd => self.ins(&format!("and rax, {}", rreg)),
                        BinOp::BitOr => self.ins(&format!("or rax, {}", rreg)),
                        BinOp::BitXor => self.ins(&format!("xor rax, {}", rreg)),
                        BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte => {
                            self.ins(&format!("cmp rax, {}", rreg));
                            let set = match op {
                                BinOp::Eq => "sete",
                                BinOp::Neq => "setne",
                                BinOp::Lt => "setl",
                                BinOp::Lte => "setle",
                                BinOp::Gt => "setg",
                                BinOp::Gte => "setge",
                                _ => unreachable!(),
                            };
                            self.ins(&format!("{} al", set));
                            self.ins("movzx rax, al");
                        }
                        _ => unreachable!(),
                    }
                    return;
                }
            }
            if self.opt_enabled
                && Self::is_simple_int_atom(lhs)
                && matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor
                )
            {
                self.emit_expr(rhs, slot_types);
                let lreg = self.resolve_int_atom(lhs, "rcx").unwrap();
                match op {
                    BinOp::Add => self.ins(&format!("add rax, {}", lreg)),
                    BinOp::Mul => self.ins(&format!("imul rax, {}", lreg)),
                    BinOp::BitAnd => self.ins(&format!("and rax, {}", lreg)),
                    BinOp::BitOr => self.ins(&format!("or rax, {}", lreg)),
                    BinOp::BitXor => self.ins(&format!("xor rax, {}", lreg)),
                    BinOp::Sub => {
                        self.ins("mov r10, rax");
                        self.ins(&format!("mov rax, {}", lreg));
                        self.ins("sub rax, r10");
                    }
                    _ => unreachable!(),
                }
                return;
            }
        }

        self.emit_expr(lhs, slot_types);
        self.ins("sub rsp, 16");
        self.ins("mov qword ptr [rsp], rax");
        self.emit_expr(rhs, slot_types);
        self.ins("mov rcx, rax");
        self.ins("mov rax, qword ptr [rsp]");
        self.ins("add rsp, 16");

        if lhs.ty == Type::Str && rhs.ty == Type::Str && matches!(op, BinOp::Eq | BinOp::Neq) {
            self.ins("mov rdi, rax");
            self.ins("mov rsi, rcx");
            self.ins("call strcmp@PLT");
            self.ins("test eax, eax");
            self.ins(if op == BinOp::Eq { "sete al" } else { "setne al" });
            self.ins("movzx rax, al");
            return;
        }

        if check_div_zero && matches!(op, BinOp::Div | BinOp::Mod) {
            let ok_lbl = self.next_label("div_ok");
            self.ins("test rcx, rcx");
            self.ins(&format!("jnz {}", ok_lbl));
            self.emit_trap_with_message("division by zero");
            self.line(&format!("{}:", ok_lbl));
        }

        match op {
            BinOp::Add => self.ins("add rax, rcx"),
            BinOp::Sub => self.ins("sub rax, rcx"),
            BinOp::Mul => self.ins("imul rax, rcx"),
            BinOp::Div => {
                let general = self.next_label("div_general");
                let done = self.next_label("div_done");
                self.ins("movabs r10, -9223372036854775808");
                self.ins("cmp rcx, -1");
                self.ins(&format!("jne {}", general));
                self.ins("cmp rax, r10");
                self.ins(&format!("jne {}", general));
                self.ins(&format!("jmp {}", done));
                self.line(&format!("{}:", general));
                self.ins("cqo");
                self.ins("idiv rcx");
                self.line(&format!("{}:", done));
            }
            BinOp::Mod => {
                let general = self.next_label("mod_general");
                let done = self.next_label("mod_done");
                self.ins("movabs r10, -9223372036854775808");
                self.ins("cmp rcx, -1");
                self.ins(&format!("jne {}", general));
                self.ins("cmp rax, r10");
                self.ins(&format!("jne {}", general));
                self.ins("xor eax, eax");
                self.ins(&format!("jmp {}", done));
                self.line(&format!("{}:", general));
                self.ins("cqo");
                self.ins("idiv rcx");
                self.ins("mov rax, rdx");
                self.line(&format!("{}:", done));
            }
            BinOp::BitAnd => self.ins("and rax, rcx"),
            BinOp::BitOr => self.ins("or rax, rcx"),
            BinOp::BitXor => self.ins("xor rax, rcx"),
            BinOp::Shl => self.ins("shl rax, cl"),
            BinOp::Shr => {
                self.ins(if lhs.ty == Type::U8 { "shr rax, cl" } else { "sar rax, cl" });
            }
            BinOp::Eq => { self.ins("cmp rax, rcx"); self.ins("sete al"); self.ins("movzx rax, al"); }
            BinOp::Neq => { self.ins("cmp rax, rcx"); self.ins("setne al"); self.ins("movzx rax, al"); }
            BinOp::Lt => { self.ins("cmp rax, rcx"); self.ins("setl al"); self.ins("movzx rax, al"); }
            BinOp::Lte => { self.ins("cmp rax, rcx"); self.ins("setle al"); self.ins("movzx rax, al"); }
            BinOp::Gt => { self.ins("cmp rax, rcx"); self.ins("setg al"); self.ins("movzx rax, al"); }
            BinOp::Gte => { self.ins("cmp rax, rcx"); self.ins("setge al"); self.ins("movzx rax, al"); }
            BinOp::And | BinOp::Or => unreachable!(),
        }

        if lhs.ty == Type::U8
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
            self.ins("and rax, 255");
        }
    }

    fn emit_print(&mut self, newline: bool, args: &[TExpr], slot_types: &[Type]) {
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.ins("mov edi, 32");
                self.ins("call putchar@PLT");
            }
            self.emit_expr(arg, slot_types);
            match arg.ty {
                Type::Int | Type::U8 | Type::Enum(_, _) => {
                    self.uses_fmt_int = true;
                    self.ins("mov rsi, rax");
                    self.ins("lea rdi, [rip + .Lqed_fmt_int]");
                    self.ins("xor eax, eax");
                    self.ins("call printf@PLT");
                }
                Type::Float => {
                    self.uses_fmt_flt = true;
                    self.ins("lea rdi, [rip + .Lqed_fmt_flt]");
                    self.ins("mov eax, 1");
                    self.ins("call printf@PLT");
                }
                Type::Str => {
                    self.uses_fmt_str = true;
                    self.ins("mov rsi, rax");
                    self.ins("lea rdi, [rip + .Lqed_fmt_str]");
                    self.ins("xor eax, eax");
                    self.ins("call printf@PLT");
                }
                Type::Ptr | Type::Pointer(_) | Type::Slice(_) | Type::Fn { .. } | Type::Null => {
                    self.uses_fmt_ptr = true;
                    self.ins("mov rsi, rax");
                    self.ins("lea rdi, [rip + .Lqed_fmt_ptr]");
                    self.ins("xor eax, eax");
                    self.ins("call printf@PLT");
                }
                Type::Bool => {
                    self.uses_fmt_str = true;
                    self.uses_bool_strs = true;
                    self.ins("lea rcx, [rip + .Lqed_true]");
                    self.ins("lea rdx, [rip + .Lqed_false]");
                    self.ins("test rax, rax");
                    self.ins("cmovne rsi, rcx");
                    self.ins("cmove rsi, rdx");
                    self.ins("lea rdi, [rip + .Lqed_fmt_str]");
                    self.ins("xor eax, eax");
                    self.ins("call printf@PLT");
                }
                Type::Void | Type::CInt32 | Type::Struct(_, _) | Type::Generic(_, _, _) => {
                    unreachable!()
                }
            }
        }
        if newline {
            self.ins("mov edi, 10");
            self.ins("call putchar@PLT");
        }
    }
}
