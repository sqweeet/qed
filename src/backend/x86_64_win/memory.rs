use crate::opt::regalloc::SlotLoc;
use crate::syntax::ast::{Narrow, Type};

use super::Codegen;

impl Codegen {
    // Keep explicit C calls unchanged. Only compiler-owned allocations trap.
    pub(super) fn emit_checked_calloc(&mut self) {
        self.emit_shadowed_call("calloc");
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
        self.emit_load_imm("rdx", stride as i64);
        if let Some(slot) = arena {
            self.ins("imul rdx, rax");
            self.emit_arena_alloc_call(slot);
        } else {
            // calloc(0, stride) may legally return null.
            self.ins("mov rcx, 1");
            self.ins("test rax, rax");
            self.ins("cmovne rcx, rax");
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

    /// Allocates `rdx` bytes from the arena whose head chunk pointer lives in `arena_slot`.
    /// Result pointer returned in `rax`.
    pub(super) fn emit_arena_alloc_call(&mut self, arena_slot: usize) {
        self.uses_arena = true;
        self.emit_local_addr(arena_slot, "rcx");
        self.emit_shadowed_call(".Lqed_arena_alloc");
    }

    pub(super) fn emit_arena_destroy(&mut self, arena_slot: usize, zeroize: bool) {
        self.uses_arena = true;
        self.emit_load_local_int(arena_slot, "rcx");
        self.ins(&format!("mov edx, {}", if zeroize { 1 } else { 0 }));
        self.emit_shadowed_call(".Lqed_arena_destroy");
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
        self.ins("mov rcx, rax");
        self.emit_shadowed_call("free");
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
        self.ins("mov r8, qword ptr [rax]"); // data ptr
        if zeroize {
            let zskip = self.next_label("zsl_skip");
            let zloop = self.next_label("zsl_loop");
            self.ins("test r8, r8");
            self.ins(&format!("jz {}", zskip));
            self.ins("mov rdx, qword ptr [rax + 8]"); // len
            self.ins(&format!("imul rdx, rdx, {elem_size}"));
            self.ins("mov r10, r8");
            self.ins("lea r11, [r10 + rdx]");
            self.line(&format!("{}:", zloop));
            self.ins("cmp r10, r11");
            self.ins(&format!("jae {}", zskip));
            self.ins("mov byte ptr [r10], 0");
            self.ins("inc r10");
            self.ins(&format!("jmp {}", zloop));
            self.line(&format!("{}:", zskip));
        }
        self.ins("mov rcx, r8");
        self.emit_shadowed_call("free");
        self.ins("mov rcx, qword ptr [rsp]");
        self.ins("add rsp, 16");
        if zeroize {
            self.ins("mov qword ptr [rcx], 0");
            self.ins("mov qword ptr [rcx + 8], 0");
        }
        self.emit_shadowed_call("free");
        self.ins("xor eax, eax");
        self.emit_store_local_int(slot, "rax");
        self.line(&format!("{}:", skip));
    }

    pub(super) fn emit_arena_runtime_helpers(&mut self) {
        // Microsoft x64 ABI: rcx = &arena_slot, rdx = requested size -> rax = ptr.
        self.line(".Lqed_arena_alloc:");
        self.ins("push rbp");
        self.ins("mov rbp, rsp");
        self.ins("push rbx");
        self.ins("push r12");
        self.ins("mov rbx, rcx"); // &arena_slot
        self.ins("mov rax, rdx");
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
        self.ins("lea r8, [r12 + 24]");
        self.ins("mov rax, 65536");
        self.ins("cmp r8, rax");
        self.ins("cmovl r8, rax");
        self.ins("sub rsp, 16");
        self.ins("mov qword ptr [rsp], r8"); // save capacity
        self.ins("mov ecx, 1");
        self.ins("mov rdx, r8");
        self.emit_checked_calloc();
        self.ins("mov r8, qword ptr [rsp]");
        self.ins("add rsp, 16");
        self.ins("mov rdx, qword ptr [rbx]"); // old chunk
        self.ins("mov qword ptr [rax], rdx"); // prev
        self.ins("lea rcx, [r12 + 24]");
        self.ins("mov qword ptr [rax + 8], rcx"); // cursor
        self.ins("mov qword ptr [rax + 16], r8"); // capacity
        self.ins("mov qword ptr [rbx], rax");
        self.ins("add rax, 24");
        self.ins("pop r12");
        self.ins("pop rbx");
        self.ins("pop rbp");
        self.ins("ret");
        self.line("");

        // Microsoft x64 ABI: rcx = head chunk, rdx = zeroize flag.
        self.line(".Lqed_arena_destroy:");
        self.ins("push rbp");
        self.ins("mov rbp, rsp");
        self.ins("push rbx");
        self.ins("push r12");
        self.ins("mov rbx, rcx"); // cur chunk
        self.ins("mov r12, rdx"); // zeroize flag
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
        self.ins("mov rcx, rbx");
        self.emit_shadowed_call("free");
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
}

/// Loads and stores of single values, each at its size in memory.
impl Codegen {
    /// Loads from `[place]` into `rax` or `xmm0`.
    pub(super) fn emit_load_at(&mut self, ty: &Type, place: &str) {
        let load = match ty {
            Type::Float => "movsd xmm0, qword ptr",
            Type::F32 => "movss xmm0, dword ptr",
            Type::U8 | Type::Narrow(Narrow::U8) => "movzx rax, byte ptr",
            Type::Narrow(Narrow::I8) => "movsx rax, byte ptr",
            Type::Narrow(Narrow::I16) => "movsx rax, word ptr",
            Type::Narrow(Narrow::U16) => "movzx eax, word ptr",
            Type::Narrow(Narrow::I32) => "movsxd rax, dword ptr",
            Type::Narrow(Narrow::U32) => "mov eax, dword ptr",
            _ => "mov rax, qword ptr",
        };
        self.ins(&format!("{load} [{place}]"));
    }

    /// Stores `rax` or `xmm0` at `[place]`.
    pub(super) fn emit_store_at(&mut self, ty: &Type, place: &str) {
        let (mov, reg) = match (ty, ty.elem_size_bytes()) {
            (Type::Float, _) => ("movsd qword ptr", "xmm0"),
            (Type::F32, _) => ("movss dword ptr", "xmm0"),
            (_, 1) => ("mov byte ptr", "al"),
            (_, 2) => ("mov word ptr", "ax"),
            (_, 4) => ("mov dword ptr", "eax"),
            _ => ("mov qword ptr", "rax"),
        };
        self.ins(&format!("{mov} [{place}], {reg}"));
    }

    pub(super) fn emit_load_elem(&mut self, ty: &Type, base: &str, index: &str) {
        self.emit_load_at(ty, &format!("{base} + {index} * {}", ty.elem_size_bytes()));
    }

    pub(super) fn emit_store_elem(&mut self, ty: &Type, base: &str, index: &str) {
        self.emit_store_at(ty, &format!("{base} + {index} * {}", ty.elem_size_bytes()));
    }

    /// Extends the lowest bits of `rax`.
    pub(super) fn emit_narrow(&mut self, n: Narrow) {
        self.ins(match n {
            Narrow::U64 => return,
            Narrow::I8 => "movsx rax, al",
            Narrow::U8 => "movzx eax, al",
            Narrow::I16 => "movsx rax, ax",
            Narrow::U16 => "movzx eax, ax",
            Narrow::I32 => "movsxd rax, eax",
            Narrow::U32 => "mov eax, eax",
        });
    }
}
