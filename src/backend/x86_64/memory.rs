use crate::opt::regalloc::SlotLoc;
use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::Codegen;

impl Codegen {
    // Keep explicit C calls unchanged. Only compiler-owned allocations trap.
    pub(super) fn emit_checked_calloc(&mut self) {
        self.ins("call calloc@PLT");
        let ok = self.next_label("alloc_ok");
        self.ins("test rax, rax");
        self.ins(&format!("jnz {}", ok));
        self.emit_trap_with_message("allocation failed");
        self.line(&format!("{}:", ok));
    }

    /// rax holds the element count. A slice has already saved its logical length.
    pub(super) fn emit_array_alloc(&mut self, stride: usize, arena: Option<usize>) {
        let ok = self.next_label("alloc_size_ok");
        self.emit_load_imm("r10", i64::MAX / stride as i64);
        self.ins("cmp rax, r10");
        self.ins(&format!("jbe {}", ok));
        self.emit_trap_with_message("allocation size overflow");
        self.line(&format!("{}:", ok));
        self.emit_load_imm("rsi", stride as i64);
        if let Some(slot) = arena {
            self.ins("imul rsi, rax");
            self.emit_arena_alloc_call(slot);
        } else {
            // calloc(0, stride) may legally return null.
            self.ins("mov rdi, 1");
            self.ins("test rax, rax");
            self.ins("cmovne rdi, rax");
            self.emit_checked_calloc();
        }
    }

    pub(super) fn emit_local_addr(&mut self, slot: usize, dst_reg: &str) {
        let spill_idx = match self.cur_plan.loc(slot) {
            SlotLoc::Stack(idx) => idx,
            _ => unreachable!("arena slot {} must be pinned on stack", slot),
        };
        let off = self.stack_slot_offset(spill_idx);
        self.ins(&format!("lea {}, [rbp {}]", dst_reg, off));
    }

    /// Allocates `rsi` bytes from the arena whose head chunk pointer lives in `arena_slot`.
    /// Result pointer returned in `rax`.
    pub(super) fn emit_arena_alloc_call(&mut self, arena_slot: usize) {
        self.uses_arena = true;
        self.emit_local_addr(arena_slot, "rdi");
        self.ins("call .Lqed_arena_alloc");
    }

    pub(super) fn emit_arena_destroy(&mut self, arena_slot: usize, zeroize: bool) {
        self.uses_arena = true;
        self.emit_load_local_int(arena_slot, "rdi");
        self.ins(&format!("mov esi, {}", if zeroize { 1 } else { 0 }));
        self.ins("call .Lqed_arena_destroy");
        self.ins("xor eax, eax");
        self.emit_store_local_int(arena_slot, "rax");
    }

    pub(super) fn emit_drop_ptr(&mut self, slot: usize, zero_bytes: Option<usize>) {
        let skip = self.next_label("drop_skip");
        self.emit_load_local_int(slot, "rax");
        self.ins("test rax, rax");
        self.ins(&format!("jz {}", skip));
        if let Some(n) = zero_bytes {
            if n > 0 {
                let zloop = self.next_label("zptr_loop");
                let zdone = self.next_label("zptr_done");
                self.ins("mov r10, rax");
                self.emit_load_imm("r11", n as i64);
                self.ins("add r11, r10");
                self.line(&format!("{}:", zloop));
                self.ins("cmp r10, r11");
                self.ins(&format!("jae {}", zdone));
                self.ins("mov byte ptr [r10], 0");
                self.ins("inc r10");
                self.ins(&format!("jmp {}", zloop));
                self.line(&format!("{}:", zdone));
            }
        }
        self.ins("mov rdi, rax");
        self.ins("call free@PLT");
        self.ins("xor eax, eax");
        self.emit_store_local_int(slot, "rax");
        self.line(&format!("{}:", skip));
    }

    pub(super) fn emit_drop_slice(&mut self, slot: usize, elem_size: usize, zeroize: bool) {
        let skip = self.next_label("dropsl_skip");
        self.emit_load_local_int(slot, "rax");
        self.ins("test rax, rax");
        self.ins(&format!("jz {}", skip));
        self.ins("sub rsp, 16");
        self.ins("mov qword ptr [rsp], rax"); // save header ptr
        self.ins("mov rdi, qword ptr [rax]"); // data ptr
        if zeroize {
            let zskip = self.next_label("zsl_skip");
            let zloop = self.next_label("zsl_loop");
            self.ins("test rdi, rdi");
            self.ins(&format!("jz {}", zskip));
            self.ins("mov rcx, qword ptr [rax + 8]"); // len
            if elem_size == 8 {
                self.ins("shl rcx, 3");
            }
            self.ins("mov r10, rdi");
            self.ins("lea r11, [r10 + rcx]");
            self.line(&format!("{}:", zloop));
            self.ins("cmp r10, r11");
            self.ins(&format!("jae {}", zskip));
            self.ins("mov byte ptr [r10], 0");
            self.ins("inc r10");
            self.ins(&format!("jmp {}", zloop));
            self.line(&format!("{}:", zskip));
        }
        self.ins("call free@PLT");
        self.ins("mov rdi, qword ptr [rsp]");
        self.ins("add rsp, 16");
        if zeroize {
            self.ins("mov qword ptr [rdi], 0");
            self.ins("mov qword ptr [rdi + 8], 0");
        }
        self.ins("call free@PLT");
        self.ins("xor eax, eax");
        self.emit_store_local_int(slot, "rax");
        self.line(&format!("{}:", skip));
    }

    pub(super) fn emit_arena_runtime_helpers(&mut self) {
        self.line(".Lqed_arena_alloc:");
        self.ins("push rbp");
        self.ins("mov rbp, rsp");
        self.ins("push rbx");
        self.ins("push r12");
        self.ins("mov rbx, rdi"); // &arena_slot
        self.ins("mov rax, rsi");
        // Reserve 24 bytes for the header and up to 7 for alignment.
        self.emit_load_imm("r10", i64::MAX - 31);
        self.ins("cmp rax, r10");
        self.ins("jbe .Lqed_arena_size_ok");
        self.emit_trap_with_message("allocation size overflow");
        self.line(".Lqed_arena_size_ok:");
        self.ins("cmp rax, 8");
        self.ins("mov rcx, 8");
        self.ins("cmovl rax, rcx");
        self.ins("add rax, 7");
        self.ins("and rax, -8");
        self.ins("mov r12, rax"); // aligned size >= 8

        // Fast path: bump cursor in current chunk
        self.ins("mov rdx, qword ptr [rbx]");
        self.ins("test rdx, rdx");
        self.ins("jz .Lqed_arena_grow");
        self.ins("mov rcx, qword ptr [rdx + 8]"); // cursor
        self.ins("mov r8, qword ptr [rdx + 16]"); // capacity
        self.ins("lea r9, [rcx + r12]");
        self.ins("cmp r9, r8");
        self.ins("ja .Lqed_arena_grow"); // Two nonnegative i64 sizes fit in u64.
        self.ins("mov qword ptr [rdx + 8], r9");
        self.ins("lea rax, [rdx + rcx]");
        self.ins("pop r12");
        self.ins("pop rbx");
        self.ins("pop rbp");
        self.ins("ret");

        // Slow path: allocate new chunk via calloc(1, max(65536, bytes + 24))
        self.line(".Lqed_arena_grow:");
        self.ins("lea rsi, [r12 + 24]");
        self.ins("mov rax, 65536");
        self.ins("cmp rsi, rax");
        self.ins("cmovl rsi, rax");
        self.ins("sub rsp, 16");
        self.ins("mov qword ptr [rsp], rsi"); // save capacity
        self.ins("mov edi, 1");
        self.emit_checked_calloc();
        self.ins("mov rsi, qword ptr [rsp]");
        self.ins("add rsp, 16");
        self.ins("mov rdx, qword ptr [rbx]"); // old chunk
        self.ins("mov qword ptr [rax], rdx"); // prev
        self.ins("lea rcx, [r12 + 24]");
        self.ins("mov qword ptr [rax + 8], rcx"); // cursor
        self.ins("mov qword ptr [rax + 16], rsi"); // capacity
        self.ins("mov qword ptr [rbx], rax");
        self.ins("add rax, 24");
        self.ins("pop r12");
        self.ins("pop rbx");
        self.ins("pop rbp");
        self.ins("ret");
        self.line("");

        self.line(".Lqed_arena_destroy:");
        self.ins("push rbp");
        self.ins("mov rbp, rsp");
        self.ins("push rbx");
        self.ins("push r12");
        self.ins("mov rbx, rdi"); // cur chunk
        self.ins("mov r12, rsi"); // zeroize flag
        self.line(".Lqed_arena_dloop:");
        self.ins("test rbx, rbx");
        self.ins("jz .Lqed_arena_ddone");
        self.ins("mov rax, qword ptr [rbx]"); // prev
        self.ins("sub rsp, 16");
        self.ins("mov qword ptr [rsp], rax");
        self.ins("test r12, r12");
        self.ins("jz .Lqed_arena_dfree");
        self.ins("mov rcx, qword ptr [rbx + 16]"); // capacity (multiple of 8)
        self.ins("xor edx, edx");
        self.line(".Lqed_arena_zloop:");
        self.ins("cmp rdx, rcx");
        self.ins("jae .Lqed_arena_dfree");
        self.ins("mov qword ptr [rbx + rdx], 0");
        self.ins("add rdx, 8");
        self.ins("jmp .Lqed_arena_zloop");
        self.line(".Lqed_arena_dfree:");
        self.ins("mov rdi, rbx");
        self.ins("call free@PLT");
        self.ins("mov rbx, qword ptr [rsp]");
        self.ins("add rsp, 16");
        self.ins("jmp .Lqed_arena_dloop");
        self.line(".Lqed_arena_ddone:");
        self.ins("pop r12");
        self.ins("pop rbx");
        self.ins("pop rbp");
        self.ins("ret");
        self.line("");
    }

    pub(super) fn emit_str_build(
        &mut self,
        parts: &[TExpr],
        arena_slot: Option<usize>,
        slot_types: &[Type],
    ) {
        let k = parts.len();
        let num_bufs = parts
            .iter()
            .filter(|p| !matches!(p.ty, Type::Str | Type::Bool))
            .count();
        let dst_off = k * 16;
        let cur_off = dst_off + 8;
        let bufs_base = (k + 1) * 16;
        let ws_bytes = bufs_base + num_bufs * 32;

        self.ins(&format!("sub rsp, {}", ws_bytes));

        let mut buf_idx = 0usize;
        for (i, part) in parts.iter().enumerate() {
            let ptr_off = i * 16;
            let len_off = ptr_off + 8;
            self.emit_expr(part, slot_types);
            match part.ty {
                Type::Str => {
                    self.ins(&format!("mov qword ptr [rsp + {}], rax", ptr_off));
                    self.ins("mov rdi, rax");
                    self.ins("call strlen@PLT");
                    self.ins(&format!("mov qword ptr [rsp + {}], rax", len_off));
                }
                Type::Bool => {
                    self.uses_bool_strs = true;
                    self.ins("lea rcx, [rip + .Lqed_true]");
                    self.ins("lea rdx, [rip + .Lqed_false]");
                    self.ins("test rax, rax");
                    self.ins("cmovz rcx, rdx");
                    self.ins("mov r8d, 4");
                    self.ins("mov r9d, 5");
                    self.ins("cmovz r8, r9");
                    self.ins(&format!("mov qword ptr [rsp + {}], rcx", ptr_off));
                    self.ins(&format!("mov qword ptr [rsp + {}], r8", len_off));
                }
                Type::Int | Type::U8 | Type::Enum(_, _) => {
                    self.uses_fmt_int = true;
                    let boff = bufs_base + buf_idx * 32;
                    buf_idx += 1;
                    self.ins(&format!("lea rdi, [rsp + {}]", boff));
                    self.ins(&format!("mov qword ptr [rsp + {}], rdi", ptr_off));
                    self.ins("mov esi, 32");
                    self.ins("lea rdx, [rip + .Lqed_fmt_int]");
                    self.ins("mov rcx, rax");
                    self.ins("xor eax, eax");
                    self.ins("call snprintf@PLT");
                    self.ins("movsxd rax, eax");
                    self.ins(&format!("mov qword ptr [rsp + {}], rax", len_off));
                }
                Type::Float => {
                    self.uses_fmt_flt = true;
                    let boff = bufs_base + buf_idx * 32;
                    buf_idx += 1;
                    self.ins(&format!("lea rdi, [rsp + {}]", boff));
                    self.ins(&format!("mov qword ptr [rsp + {}], rdi", ptr_off));
                    self.ins("mov esi, 32");
                    self.ins("lea rdx, [rip + .Lqed_fmt_flt]");
                    self.ins("mov eax, 1");
                    self.ins("call snprintf@PLT");
                    self.ins("movsxd rax, eax");
                    self.ins(&format!("mov qword ptr [rsp + {}], rax", len_off));
                }
                Type::Ptr | Type::Pointer(_) | Type::Slice(_) | Type::Fn { .. } | Type::Null => {
                    self.uses_fmt_ptr = true;
                    let boff = bufs_base + buf_idx * 32;
                    buf_idx += 1;
                    self.ins(&format!("lea rdi, [rsp + {}]", boff));
                    self.ins(&format!("mov qword ptr [rsp + {}], rdi", ptr_off));
                    self.ins("mov esi, 32");
                    self.ins("lea rdx, [rip + .Lqed_fmt_ptr]");
                    self.ins("mov rcx, rax");
                    self.ins("xor eax, eax");
                    self.ins("call snprintf@PLT");
                    self.ins("movsxd rax, eax");
                    self.ins(&format!("mov qword ptr [rsp + {}], rax", len_off));
                }
                Type::Void | Type::CInt32 | Type::Struct(_, _) | Type::Generic(_, _, _) => {
                    unreachable!()
                }
            }
        }

        // Sum total length + 1 for NUL
        self.ins("mov rsi, 1");
        let overflow = self.next_label("str_size_overflow");
        let ok = self.next_label("str_size_ok");
        for i in 0..k {
            self.ins(&format!("add rsi, qword ptr [rsp + {}]", i * 16 + 8));
            self.ins(&format!("jc {}", overflow));
            self.ins(&format!("js {}", overflow));
        }
        self.ins(&format!("jmp {}", ok));
        self.line(&format!("{}:", overflow));
        self.emit_trap_with_message("allocation size overflow");
        self.line(&format!("{}:", ok));

        if let Some(a_slot) = arena_slot {
            self.emit_arena_alloc_call(a_slot);
        } else {
            self.ins("mov edi, 1");
            self.emit_checked_calloc();
        }
        self.ins(&format!("mov qword ptr [rsp + {}], rax", dst_off));
        self.ins(&format!("mov qword ptr [rsp + {}], rax", cur_off));

        for i in 0..k {
            self.ins(&format!("mov rdi, qword ptr [rsp + {}]", cur_off));
            self.ins(&format!("mov rsi, qword ptr [rsp + {}]", i * 16));
            self.ins(&format!("mov rdx, qword ptr [rsp + {}]", i * 16 + 8));
            self.ins("call memcpy@PLT");
            self.ins(&format!("mov rax, qword ptr [rsp + {}]", cur_off));
            self.ins(&format!("add rax, qword ptr [rsp + {}]", i * 16 + 8));
            self.ins(&format!("mov qword ptr [rsp + {}], rax", cur_off));
        }
        self.ins(&format!("mov rax, qword ptr [rsp + {}]", cur_off));
        self.ins("mov byte ptr [rax], 0");
        self.ins(&format!("mov rax, qword ptr [rsp + {}]", dst_off));
        self.ins(&format!("add rsp, {}", ws_bytes));
    }
}
