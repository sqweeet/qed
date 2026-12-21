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
            TExprKind::FloatLit(v) => {
                self.emit_load_imm("rax", v.to_bits() as i64);
                self.ins("movq xmm0, rax");
            }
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
                if slot_types.get(*slot) == Some(&Type::Float) {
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
                            self.ins("movabs rax, -9223372036854775808"); // sign bit 1<<63
                            self.ins("movq xmm1, rax");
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
            TExprKind::Call {
                target_sym,
                args,
                ret_is_i32,
                runtime_requires,
                ..
            } => {
                self.emit_call(target_sym, args, *ret_is_i32, runtime_requires, slot_types);
            }
            TExprKind::IndexLoad {
                base,
                index,
                elem_ty,
                is_slice,
                check_bounds,
            } => {
                self.emit_expr(base, slot_types);
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                self.emit_expr(index, slot_types);
                self.ins("mov rdx, qword ptr [rsp]"); // base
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
                    self.ins("mov rdx, qword ptr [rdx]"); // data ptr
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
                self.emit_expr(base, slot_types);
                if *field_ty == Type::Float {
                    self.ins(&format!("movsd xmm0, qword ptr [rax + {}]", offset));
                } else {
                    self.ins(&format!("mov rax, qword ptr [rax + {}]", offset));
                }
            }
            TExprKind::SliceLen { slice } => {
                self.emit_expr(slice, slot_types);
                self.ins("mov rax, qword ptr [rax + 8]");
            }
            TExprKind::SlicePtr { slice } => {
                self.emit_expr(slice, slot_types);
                self.ins("mov rax, qword ptr [rax]");
            }
            TExprKind::NewArray { elem_ty, len } => {
                self.emit_expr(len, slot_types);
                self.ins("mov rdi, rax");
                self.ins(&format!("mov rsi, {}", elem_ty.elem_size_bytes()));
                self.ins("call calloc@PLT");
            }
            TExprKind::MakeSlice { elem_ty, len } => {
                self.emit_expr(len, slot_types);
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax"); // save len
                self.ins("mov rdi, rax");
                self.ins(&format!("mov rsi, {}", elem_ty.elem_size_bytes()));
                self.ins("call calloc@PLT");
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax"); // save data ptr
                self.ins("mov edi, 1");
                self.ins("mov esi, 16");
                self.ins("call calloc@PLT");
                self.ins("mov rcx, qword ptr [rsp]"); // data
                self.ins("add rsp, 16");
                self.ins("mov rdx, qword ptr [rsp]"); // len
                self.ins("add rsp, 16");
                self.ins("mov qword ptr [rax], rcx");
                self.ins("mov qword ptr [rax + 8], rdx");
            }
            TExprKind::ArrayLit { elem_ty, elems } => {
                let n = elems.len() as i64;
                let stride = elem_ty.elem_size_bytes() as i64;
                self.emit_load_imm("rdi", n.max(1));
                self.ins(&format!("mov rsi, {}", stride));
                self.ins("call calloc@PLT");
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax"); // save data ptr

                for (i, e) in elems.iter().enumerate() {
                    self.emit_expr(e, slot_types);
                    self.ins("mov rdx, qword ptr [rsp]");
                    let off = (i as i64) * stride;
                    if *elem_ty == Type::U8 {
                        self.ins(&format!("mov byte ptr [rdx + {}], al", off));
                    } else if *elem_ty == Type::Float {
                        self.ins(&format!("movsd qword ptr [rdx + {}], xmm0", off));
                    } else {
                        self.ins(&format!("mov qword ptr [rdx + {}], rax", off));
                    }
                }

                self.ins("mov edi, 1");
                self.ins("mov esi, 16");
                self.ins("call calloc@PLT");
                self.ins("mov rcx, qword ptr [rsp]");
                self.ins("add rsp, 16");
                self.emit_load_imm("rdx", n);
                self.ins("mov qword ptr [rax], rcx");
                self.ins("mov qword ptr [rax + 8], rdx");
            }
            TExprKind::NewStruct {
                size_bytes,
                field_inits,
            } => {
                self.ins("mov edi, 1");
                self.emit_load_imm("rsi", *size_bytes as i64);
                self.ins("call calloc@PLT");
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                for (offset, fty, fexpr) in field_inits {
                    self.emit_expr(fexpr, slot_types);
                    self.ins("mov rdx, qword ptr [rsp]");
                    if *fty == Type::Float {
                        self.ins(&format!("movsd qword ptr [rdx + {}], xmm0", offset));
                    } else {
                        self.ins(&format!("mov qword ptr [rdx + {}], rax", offset));
                    }
                }
                self.ins("mov rax, qword ptr [rsp]");
                self.ins("add rsp, 16");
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

    fn emit_call(
        &mut self,
        target_sym: &str,
        args: &[TExpr],
        ret_is_i32: bool,
        runtime_requires: &[(TExpr, String)],
        slot_types: &[Type],
    ) {
        for (req_expr, msg) in runtime_requires {
            let ok_lbl = self.next_label("req_ok");
            self.emit_expr(req_expr, slot_types);
            self.ins("test rax, rax");
            self.ins(&format!("jnz {}", ok_lbl));
            self.emit_trap_with_message(msg);
            self.line(&format!("{}:", ok_lbl));
        }

        // Fast path: single-argument call (zero stack pushes!)
        if args.len() == 1 {
            self.emit_expr(&args[0], slot_types);
            if args[0].ty != Type::Float {
                self.ins("mov rdi, rax");
            }
            let clean_sym = elf_sym(target_sym);
            if self.defined_syms.contains(&clean_sym) {
                self.ins(&format!("call {}", clean_sym));
            } else {
                self.ins(&format!("call {}@PLT", clean_sym));
            }
            if ret_is_i32 {
                self.ins("movsxd rax, eax");
            }
            return;
        }

        // Evaluate all arguments left-to-right into 16-byte temp slots on stack
        enum ArgLoc {
            IntReg(usize),
            FltReg(usize),
            StackArg(usize), // 0 = [rsp+0], 1 = [rsp+8]
        }

        let mut plan = Vec::with_capacity(args.len());
        let (mut int_idx, mut flt_idx, mut stack_idx) = (0usize, 0usize, 0usize);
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

        // If any overflow stack args (7th/8th int arg), copy them into a 16-byte aligned outgoing area
        let overflow_bytes = if stack_idx > 0 {
            ((stack_idx * 8 + 15) / 16) * 16
        } else {
            0
        };

        // Pop evaluated temps into target registers (and r10/r11 for up to 2 stack args)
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

        let clean_sym = elf_sym(target_sym);
        let is_local = self.defined_syms.contains(&clean_sym);
        if is_local {
            self.ins(&format!("call {}", clean_sym));
        } else {
            self.ins(&format!("call {}@PLT", clean_sym));
        }

        if overflow_bytes > 0 {
            self.ins(&format!("add rsp, {}", overflow_bytes));
        }
        if ret_is_i32 {
            self.ins("movsxd rax, eax");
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
            self.emit_expr(lhs, slot_types);
            self.ins("sub rsp, 16");
            self.ins("movsd qword ptr [rsp], xmm0");
            self.emit_expr(rhs, slot_types);
            self.ins("movsd xmm1, qword ptr [rsp]");
            self.ins("add rsp, 16");
            // lhs in xmm1, rhs in xmm0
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

        // Fast path: integer binary op with i32 immediate or local RHS (no stack push/pop!)
        if lhs.ty == Type::Int {
            if let TExprKind::IntLit(imm) = rhs.kind {
                if (i32::MIN as i64..=i32::MAX as i64).contains(&imm) {
                    match op {
                        BinOp::Add => { self.emit_expr(lhs, slot_types); self.ins(&format!("add rax, {}", imm)); return; }
                        BinOp::Sub => { self.emit_expr(lhs, slot_types); self.ins(&format!("sub rax, {}", imm)); return; }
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
            if let TExprKind::LoadLocal(rslot) = rhs.kind {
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
                    self.emit_load_local_int(rslot, "rcx");
                    match op {
                        BinOp::Add => self.ins("add rax, rcx"),
                        BinOp::Sub => self.ins("sub rax, rcx"),
                        BinOp::Mul => self.ins("imul rax, rcx"),
                        BinOp::BitAnd => self.ins("and rax, rcx"),
                        BinOp::BitOr => self.ins("or rax, rcx"),
                        BinOp::BitXor => self.ins("xor rax, rcx"),
                        BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte => {
                            self.ins("cmp rax, rcx");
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
        }

        self.emit_expr(lhs, slot_types);
        self.ins("sub rsp, 16");
        self.ins("mov qword ptr [rsp], rax");
        self.emit_expr(rhs, slot_types);
        self.ins("mov rcx, rax"); // rhs in rcx
        self.ins("mov rax, qword ptr [rsp]"); // lhs in rax
        self.ins("add rsp, 16");

        if lhs.ty == Type::Str && matches!(op, BinOp::Eq | BinOp::Neq) {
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
                self.ins("cqo");
                self.ins("idiv rcx");
            }
            BinOp::Mod => {
                self.ins("cqo");
                self.ins("idiv rcx");
                self.ins("mov rax, rdx");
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
                    // xmm0 already holds the f64 value!
                    self.ins("lea rdi, [rip + .Lqed_fmt_flt]");
                    self.ins("mov eax, 1"); // 1 XMM register argument per SysV ABI
                    self.ins("call printf@PLT");
                }
                Type::Str => {
                    self.uses_fmt_str = true;
                    self.ins("mov rsi, rax");
                    self.ins("lea rdi, [rip + .Lqed_fmt_str]");
                    self.ins("xor eax, eax");
                    self.ins("call printf@PLT");
                }
                Type::Ptr | Type::Pointer(_) | Type::Slice(_) | Type::Null => {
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
                Type::Void | Type::CInt32 | Type::Struct(_, _) => unreachable!(),
            }
        }
        if newline {
            self.ins("mov edi, 10");
            self.ins("call putchar@PLT");
        }
    }
}
