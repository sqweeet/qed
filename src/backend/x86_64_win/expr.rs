use crate::backend::frame::{field_store, ReturnFix};
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Narrow, Type, UnaryOp};

use super::asm::coff_sym;
use super::Codegen;
use super::WIN_INT_REGS;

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
                } else if slot_types.get(*slot).is_some_and(Type::is_float) {
                    self.emit_load_local_flt(*slot, "xmm0");
                } else {
                    self.emit_load_local_int(*slot, "rax");
                }
            }
            TExprKind::Unary { op, expr: inner } => {
                self.emit_expr(inner, slot_types);
                match op {
                    UnaryOp::Neg => {
                        if inner.ty.is_float() {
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
                    (Type::Narrow(Narrow::U64), Type::Float) => self.emit_u64_to_float("sd"),
                    (Type::Narrow(Narrow::U64), Type::F32) => self.emit_u64_to_float("ss"),
                    (Type::Float, Type::Narrow(Narrow::U64)) => self.emit_float_to_u64(),
                    (Type::Int | Type::U8, Type::Float) => self.ins("cvtsi2sd xmm0, rax"),
                    (Type::Float, Type::Int) => self.emit_float_to_int(),
                    (Type::Float, Type::U8) => {
                        self.emit_float_to_int();
                        self.ins("and rax, 255");
                    }
                    (Type::Float, Type::F32) => self.ins("cvtsd2ss xmm0, xmm0"),
                    (Type::F32, Type::Float) => self.ins("cvtss2sd xmm0, xmm0"),
                    (_, Type::F32) => self.ins("cvtsi2ss xmm0, rax"),
                    (_, Type::U8) => self.ins("and rax, 255"),
                    (_, Type::Narrow(n)) => self.emit_narrow(*n),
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
                let clean = coff_sym(target_sym);
                if self.defined_syms.contains(&clean) {
                    self.ins(&format!("lea rax, [rip + {clean}]"));
                } else {
                    self.foreign(&format!("leaq {clean}(%rip), %rax"));
                }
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
                callee_key,
                args,
                runtime_requires,
                ..
            } => {
                let (ret, variadic) = self.call_sigs.get(callee_key).map_or((ReturnFix::Full, None), |s| (s.ret, s.variadic));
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
                    ret,
                    variadic,
                    runtime_requires,
                    slot_types,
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
                    if stride == 8 {
                        self.ins("shl rax, 3");
                    } else if stride != 1 {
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
                    self.emit_load_elem(elem_ty, &base_ptr, &ireg);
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
                self.emit_load_elem(elem_ty, "rdx", "rax");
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
                self.emit_load_at(field_store(field_ty), &format!("{} + {}", breg, offset));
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
                // A null string is an empty text.
                let done = self.next_label("text_len");
                self.ins("test rax, rax");
                self.ins(&format!("jz {done}"));
                self.ins("mov rcx, rax");
                self.emit_shadowed_call("strlen");
                self.line(&format!("{done}:"));
            }
            TExprKind::StrBuild { parts, specs, arena_slot } => {
                self.emit_str_build(parts, specs, *arena_slot, slot_types);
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
                self.emit_array_alloc(stride, *arena_slot);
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
                self.emit_array_alloc(stride, *arena_slot);
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                if let Some(a_slot) = arena_slot {
                    self.ins("mov edx, 16");
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.ins("mov ecx, 1");
                    self.ins("mov edx, 16");
                    self.emit_checked_calloc();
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
                if n.max(1) > i64::MAX / stride {
                    self.emit_trap_with_message("allocation size overflow");
                    return;
                }
                if let Some(a_slot) = arena_slot {
                    self.emit_load_imm("rdx", (n.max(1)) * stride);
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.emit_load_imm("rcx", n.max(1));
                    self.ins(&format!("mov rdx, {}", stride));
                    self.emit_checked_calloc();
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
                        self.emit_store_at(elem_ty, &format!("rdx + {}", off));
                    }
                }

                if let Some(a_slot) = arena_slot {
                    self.ins("mov edx, 16");
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.ins("mov ecx, 1");
                    self.ins("mov edx, 16");
                    self.emit_checked_calloc();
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
                    let total = expr.ty.slot_bytes_with(&self.layouts);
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
                            self.emit_store_at(field_store(fty), "r11");
                        }
                    }
                    self.emit_expr_scratch_addr(expr, "rax");
                    return;
                }
                if let Some(a_slot) = arena_slot {
                    self.emit_load_imm("rdx", *size_bytes as i64);
                    self.emit_arena_alloc_call(*a_slot);
                } else {
                    self.ins("mov ecx, 1");
                    self.emit_load_imm("rdx", *size_bytes as i64);
                    self.emit_checked_calloc();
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
                        self.emit_store_at(field_store(fty), &format!("rdx + {}", offset));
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
                } else if slot_types.get(*slot).is_some_and(Type::is_float) {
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
                    self.ins("mov rcx, qword ptr [rax]");
                    self.emit_shadowed_call("free");
                    self.ins("mov rcx, qword ptr [rsp]");
                    self.ins("add rsp, 16");
                    self.emit_shadowed_call("free");
                    self.line(&format!("{}:", skip_lbl));
                } else {
                    self.ins("mov rcx, rax");
                    self.emit_shadowed_call("free");
                }
            }
            TExprKind::BuiltinPrint { newline, stderr, args } => {
                self.emit_print(*newline, *stderr, args, slot_types);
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

    /// Loads a direct atom argument into the register for POSITION `pos`
    /// (`rcx/rdx/r8/r9` for int, `xmm0..xmm3` for float — positional, not per-type).
    fn emit_direct_arg_into(&mut self, arg: &TExpr, is_flt: bool, pos: usize) {
        if is_flt {
            let xmm = format!("xmm{}", pos);
            match &arg.kind {
                TExprKind::FloatLit(v) => self.emit_load_flt_imm(&xmm, *v),
                TExprKind::LoadLocal(slot) => self.emit_load_local_flt(*slot, &xmm),
                _ => unreachable!(),
            }
            // Microsoft x64 variadic ABI: mirror the f64 bits into the integer
            // register of the same position (harmless for non-variadic callees).
            self.ins(&format!("movq {}, {}", WIN_INT_REGS[pos], xmm));
        } else {
            let reg = WIN_INT_REGS[pos];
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
        // PE/COFF: direct `call` both for internal functions and CRT imports
        // (the linker resolves externals through the import thunk automatically).
        let clean_sym = coff_sym(target_sym);
        if self.defined_syms.contains(&clean_sym) {
            self.ins(&format!("call {clean_sym}"));
        } else {
            self.foreign(&format!("call {clean_sym}"));
        }
    }

    /// Extends a narrow C result to a QED value.
    fn emit_return_fix(&mut self, ret: ReturnFix) {
        match ret {
            ReturnFix::Full => {}
            ReturnFix::Int32 => self.ins("movsxd rax, eax"),
            ReturnFix::Byte => self.ins("movzx eax, al"),
            ReturnFix::Narrow(n) => self.emit_narrow(n),
            ReturnFix::Bool => {
                self.ins("test al, al");
                self.ins("setne al");
                self.ins("movzx eax, al");
            }
        }
    }

    /// Evaluates one argument. A struct that a later argument may change is
    /// copied now; the callee only copies it on entry.
    fn emit_arg(&mut self, arg: &TExpr, slot_types: &[Type]) {
        self.emit_expr(arg, slot_types);
        let is_result = matches!(arg.kind, TExprKind::NewStruct { .. } | TExprKind::Call { .. } | TExprKind::CallIndirect { .. });
        let scratch = self.cur_expr_scratch.get(&(arg as *const TExpr as usize)).copied();
        if let Some((_, size)) = scratch.filter(|_| !is_result) {
            self.ins("mov r10, rax");
            self.emit_expr_scratch_addr(arg, "r11");
            self.emit_copy_bytes_with("r11", "r10", size, "rax");
            self.ins("mov rax, r11");
        }
    }

    fn emit_call(
        &mut self,
        target_sym: &str,
        args: &[TExpr],
        ret: ReturnFix,
        variadic: Option<usize>,
        runtime_requires: &[(TExpr, String)],
        slot_types: &[Type],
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
        let force_general = sret_rel.is_some() || has_vs_arg || variadic.is_some();

        if !force_general && args.is_empty() {
            self.ins("sub rsp, 32");
            self.emit_call_target(target_sym);
            self.ins("add rsp, 32");
            self.emit_return_fix(ret);
            return;
        }

        if !force_general && args.len() == 1 {
            self.emit_expr(&args[0], slot_types);
            if args[0].ty.is_float() {
                self.ins("movq rcx, xmm0");
            } else {
                self.ins("mov rcx, rax");
            }
            self.ins("sub rsp, 32");
            self.emit_call_target(target_sym);
            self.ins("add rsp, 32");
            self.emit_return_fix(ret);
            return;
        }

        if !force_general
            && self.opt_enabled
            && args.len() <= WIN_INT_REGS.len()
            && args[1..].iter().all(Self::is_direct_call_arg)
        {
            self.emit_expr(&args[0], slot_types);
            if args[0].ty.is_float() {
                self.ins("movq rcx, xmm0");
            } else {
                self.ins("mov rcx, rax");
            }
            for (j, arg) in args[1..].iter().enumerate() {
                self.emit_direct_arg_into(arg, arg.ty.is_float(), j + 1);
            }
            self.ins("sub rsp, 32");
            self.emit_call_target(target_sym);
            self.ins("add rsp, 32");
            self.emit_return_fix(ret);
            return;
        }

        // Floats travel in both register files, which is what `...` needs too.
        let n = args.len();
        let sret = sret_rel.is_some();
        let total_pos = n + if sret { 1 } else { 0 };
        if let Some(rel) = sret_rel {
            let off = self.cur_extra_base + rel as i64;
            self.emit_rbp_addr("rax", off);
            self.ins("sub rsp, 16");
            self.ins("mov qword ptr [rsp], rax");
        }
        for arg in args {
            self.emit_arg(arg, slot_types);
            self.ins("sub rsp, 16");
            if arg.ty.is_float() {
                self.ins("movsd qword ptr [rsp], xmm0");
            } else {
                self.ins("mov qword ptr [rsp], rax");
            }
        }

        let n_stack = total_pos.saturating_sub(WIN_INT_REGS.len());
        let overflow_bytes = ((n_stack * 8 + 15) / 16) * 16;
        let reserve = 32 + overflow_bytes;
        self.ins(&format!("sub rsp, {}", reserve));
        for p in 0..total_pos {
            let src_off = reserve + 16 * (total_pos - 1 - p);
            if p == 0 && sret {
                self.ins(&format!(
                    "mov {}, qword ptr [rsp + {}]",
                    WIN_INT_REGS[0], src_off
                ));
            } else {
                let ai = p - if sret { 1 } else { 0 };
                let arg = &args[ai];
                if p < WIN_INT_REGS.len() {
                    if arg.ty.is_float() {
                        self.ins(&format!(
                            "movsd xmm{}, qword ptr [rsp + {}]",
                            p, src_off
                        ));
                        self.ins(&format!("movq {}, xmm{}", WIN_INT_REGS[p], p));
                    } else {
                        self.ins(&format!(
                            "mov {}, qword ptr [rsp + {}]",
                            WIN_INT_REGS[p], src_off
                        ));
                    }
                } else {
                    let dst_off = 32 + (p - WIN_INT_REGS.len()) * 8;
                    self.ins(&format!("mov r10, qword ptr [rsp + {}]", src_off));
                    self.ins(&format!("mov qword ptr [rsp + {}], r10", dst_off));
                }
            }
        }

        self.emit_call_target(target_sym);
        self.ins(&format!("add rsp, {}", reserve + 16 * total_pos));
        self.emit_return_fix(ret);
    }

    fn emit_call_indirect(
        &mut self,
        callee: &TExpr,
        args: &[TExpr],
        slot_types: &[Type],
        sret_rel: Option<usize>,
    ) {
        self.emit_expr(callee, slot_types);
        self.ins("sub rsp, 16");
        self.ins("mov qword ptr [rsp], rax");
        let n = args.len();
        let sret = sret_rel.is_some();
        let total_pos = n + if sret { 1 } else { 0 };
        if let Some(rel) = sret_rel {
            let off = self.cur_extra_base + rel as i64;
            self.emit_rbp_addr("rax", off);
            self.ins("sub rsp, 16");
            self.ins("mov qword ptr [rsp], rax");
        }
        for arg in args {
            self.emit_expr(arg, slot_types);
            self.ins("sub rsp, 16");
            if arg.ty.is_float() {
                self.ins("movsd qword ptr [rsp], xmm0");
            } else {
                self.ins("mov qword ptr [rsp], rax");
            }
        }
        let n_stack = total_pos.saturating_sub(WIN_INT_REGS.len());
        let overflow_bytes = ((n_stack * 8 + 15) / 16) * 16;
        let reserve = 32 + overflow_bytes;
        self.ins(&format!("sub rsp, {}", reserve));
        for p in 0..total_pos {
            let src_off = reserve + 16 * (total_pos - 1 - p);
            if p == 0 && sret {
                self.ins(&format!(
                    "mov {}, qword ptr [rsp + {}]",
                    WIN_INT_REGS[0], src_off
                ));
            } else {
                let ai = p - if sret { 1 } else { 0 };
                let arg = &args[ai];
                if p < WIN_INT_REGS.len() {
                    if arg.ty.is_float() {
                        self.ins(&format!(
                            "movsd xmm{}, qword ptr [rsp + {}]",
                            p, src_off
                        ));
                        self.ins(&format!("movq {}, xmm{}", WIN_INT_REGS[p], p));
                    } else {
                        self.ins(&format!(
                            "mov {}, qword ptr [rsp + {}]",
                            WIN_INT_REGS[p], src_off
                        ));
                    }
                } else {
                    let dst_off = 32 + (p - WIN_INT_REGS.len()) * 8;
                    self.ins(&format!("mov r10, qword ptr [rsp + {}]", src_off));
                    self.ins(&format!("mov qword ptr [rsp + {}], r10", dst_off));
                }
            }
        }
        let target_off = reserve + 16 * total_pos;
        self.ins(&format!("mov rax, qword ptr [rsp + {}]", target_off));
        self.ins("call rax");
        self.ins(&format!("add rsp, {}", reserve + 16 * (total_pos + 1)));
    }

    /// Compares into rax. `lhs` is a temporary and may be overwritten.
    /// `ucomisd` reports NaN as equal and as below, so those tests use the
    /// mask forms, which are false for NaN.
    fn emit_float_cmp(&mut self, op: BinOp, lhs: &str, rhs: &str) {
        let mask = match op {
            BinOp::Eq => "cmpeqsd",
            BinOp::Neq => "cmpneqsd",
            BinOp::Lt => "cmpltsd",
            BinOp::Lte => "cmplesd",
            BinOp::Gt | BinOp::Gte => {
                self.ins(&format!("ucomisd {}, {}", lhs, rhs));
                self.ins(if op == BinOp::Gt { "seta al" } else { "setae al" });
                self.ins("movzx rax, al");
                return;
            }
            _ => unreachable!("not a comparison"),
        };
        self.ins(&format!("{} {}, {}", mask, lhs, rhs));
        self.ins(&format!("movq rax, {}", lhs));
        self.ins("and rax, 1");
    }

    /// `cvttsd2si` answers MIN for everything it cannot represent. Values
    /// above the range must become MAX and NaN must become 0, as on ARM.
    fn emit_float_to_int(&mut self) {
        let done = self.next_label("f2i_done");
        self.ins("cvttsd2si rax, xmm0");
        self.ins("movabs rcx, -9223372036854775808");
        self.ins("cmp rax, rcx");
        self.ins(&format!("jne {}", done));
        self.ins("xorpd xmm1, xmm1");
        self.ins("xor ecx, ecx");
        self.ins("ucomisd xmm0, xmm1");
        // Negative: keep MIN. Positive: MAX. NaN sets the parity flag.
        self.ins("seta cl");
        self.ins("sub rax, rcx");
        self.ins("ucomisd xmm0, xmm0");
        self.ins("mov ecx, 0");
        self.ins("cmovp rax, rcx");
        self.line(&format!("{}:", done));
    }

    /// `suffix` tells a `float` from an `f32`. From 2^63 on, half of the number
    /// is converted and doubled. The bit that falls out stays in the lowest one,
    /// so that the result is rounded as the whole number would be.
    fn emit_u64_to_float(&mut self, suffix: &str) {
        let large = self.next_label("u2f_large");
        let done = self.next_label("u2f_done");
        self.ins("test rax, rax");
        self.ins(&format!("js {large}"));
        self.ins(&format!("cvtsi2{suffix} xmm0, rax"));
        self.ins(&format!("jmp {done}"));
        self.line(&format!("{large}:"));
        self.ins("mov rcx, rax");
        self.ins("shr rcx, 1");
        self.ins("and rax, 1");
        self.ins("or rax, rcx");
        self.ins(&format!("cvtsi2{suffix} xmm0, rax"));
        self.ins(&format!("add{suffix} xmm0, xmm0"));
        self.line(&format!("{done}:"));
    }

    /// A number out of range becomes the nearest `u64`, and NaN becomes 0.
    fn emit_float_to_u64(&mut self) {
        let [positive, large, most, done] = ["positive", "large", "most", "done"].map(|part| self.next_label(&format!("f2u_{part}")));
        self.ins("xorpd xmm1, xmm1");
        self.ins("ucomisd xmm0, xmm1");
        self.ins(&format!("ja {positive}"));
        self.ins("xor eax, eax");
        self.ins(&format!("jmp {done}"));
        self.line(&format!("{positive}:"));
        self.emit_load_flt_imm("xmm1", 9223372036854775808.0);
        self.ins("ucomisd xmm0, xmm1");
        self.ins(&format!("jae {large}"));
        self.ins("cvttsd2si rax, xmm0");
        self.ins(&format!("jmp {done}"));
        self.line(&format!("{large}:"));
        self.ins("subsd xmm0, xmm1");
        self.ins("ucomisd xmm0, xmm1");
        self.ins(&format!("jae {most}"));
        self.ins("cvttsd2si rax, xmm0");
        self.ins("movabs rcx, -9223372036854775808");
        self.ins("xor rax, rcx");
        self.ins(&format!("jmp {done}"));
        self.line(&format!("{most}:"));
        self.ins("mov rax, -1");
        self.line(&format!("{done}:"));
    }

    fn emit_float_op_xmm0(&mut self, op: BinOp, rhs_xmm: &str) {
        match op {
            BinOp::Add => self.ins(&format!("addsd xmm0, {}", rhs_xmm)),
            BinOp::Sub => self.ins(&format!("subsd xmm0, {}", rhs_xmm)),
            BinOp::Mul => self.ins(&format!("mulsd xmm0, {}", rhs_xmm)),
            BinOp::Div => self.ins(&format!("divsd xmm0, {}", rhs_xmm)),
            _ => self.emit_float_cmp(op, "xmm0", rhs_xmm),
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

        if lhs.ty.is_float() {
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
                        _ => self.emit_float_cmp(op, "xmm1", "xmm0"),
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
                _ => self.emit_float_cmp(op, "xmm1", "xmm0"),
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
                        BinOp::UShr if (0..64).contains(&imm) => { self.emit_expr(lhs, slot_types); self.ins(&format!("shr rax, {}", imm)); return; }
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
            self.ins("mov rdx, rcx");
            self.ins("mov rcx, rax");
            // An empty text on the stack stands in for null.
            self.ins("sub rsp, 16");
            self.ins("mov qword ptr [rsp], 0");
            for reg in ["rcx", "rdx"] {
                self.ins(&format!("test {reg}, {reg}"));
                self.ins(&format!("cmovz {reg}, rsp"));
            }
            self.emit_shadowed_call("strcmp");
            self.ins("add rsp, 16");
            self.ins("test eax, eax");
            self.ins(if op == BinOp::Eq { "sete al" } else { "setne al" });
            self.ins("movzx rax, al");
            return;
        }

        if check_div_zero && op.divides() {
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
            BinOp::UDiv | BinOp::UMod => {
                self.ins("xor edx, edx");
                self.ins("div rcx");
                if op == BinOp::UMod {
                    self.ins("mov rax, rdx");
                }
            }
            BinOp::UShr => self.ins("shr rax, cl"),
            BinOp::ULt => { self.ins("cmp rax, rcx"); self.ins("setb al"); self.ins("movzx rax, al"); }
            BinOp::ULte => { self.ins("cmp rax, rcx"); self.ins("setbe al"); self.ins("movzx rax, al"); }
            BinOp::UGt => { self.ins("cmp rax, rcx"); self.ins("seta al"); self.ins("movzx rax, al"); }
            BinOp::UGte => { self.ins("cmp rax, rcx"); self.ins("setae al"); self.ins("movzx rax, al"); }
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
}
