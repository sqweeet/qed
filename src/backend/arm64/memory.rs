use crate::opt::regalloc::SlotLoc;
use crate::syntax::ast::{Narrow, Type};

use super::Codegen;

impl Codegen {
    // Only compiler-owned allocations use this wrapper. Explicit C calls
    // retain their normal ABI and may return null to user code.
    pub(super) fn emit_checked_calloc(&mut self) {
        self.ins("bl _calloc");
        let ok = self.next_label("alloc_ok");
        self.ins(&format!("cbnz x0, {}", ok));
        self.emit_trap_with_message("allocation failed");
        self.line(&format!("{}:", ok));
    }

    /// x0 holds the element count. A slice has already saved its logical length.
    pub(super) fn emit_array_alloc(&mut self, stride: usize, arena: Option<usize>) {
        let ok = self.next_label("alloc_size_ok");
        self.emit_load_imm("x10", i64::MAX / stride as i64);
        self.ins("cmp x0, x10");
        self.ins(&format!("b.ls {}", ok));
        self.emit_trap_with_message("allocation size overflow");
        self.line(&format!("{}:", ok));
        self.emit_load_imm("x1", stride as i64);
        if let Some(slot) = arena {
            self.ins("mul x1, x0, x1");
            self.emit_arena_alloc_call(slot);
        } else {
            // calloc(0, stride) may legally return null.
            self.ins("cmp x0, #0");
            self.ins("csinc x0, x0, xzr, ne");
            self.emit_checked_calloc();
        }
    }

    pub(super) fn emit_local_addr(&mut self, slot: usize, dst_reg: &str) {
        let spill_idx = match self.cur_plan.loc(slot) {
            SlotLoc::Stack(idx) => idx,
            _ => unreachable!("arena slot {} must be pinned on stack", slot),
        };
        let off = self.stack_slot_offset(spill_idx);
        if off >= 0 {
            if off <= 4095 {
                self.ins(&format!("add {}, x29, #{}", dst_reg, off));
            } else {
                self.emit_load_imm("x9", off);
                self.ins(&format!("add {}, x29, x9", dst_reg));
            }
        } else {
            let pos = -off;
            if pos <= 4095 {
                self.ins(&format!("sub {}, x29, #{}", dst_reg, pos));
            } else {
                self.emit_load_imm("x9", pos);
                self.ins(&format!("sub {}, x29, x9", dst_reg));
            }
        }
    }

    /// Allocates `x1` bytes from the arena whose head chunk pointer lives in `arena_slot`.
    /// Result pointer returned in `x0`.
    pub(super) fn emit_arena_alloc_call(&mut self, arena_slot: usize) {
        self.uses_arena = true;
        self.emit_local_addr(arena_slot, "x0");
        self.ins("bl Lqed_arena_alloc");
    }

    pub(super) fn emit_arena_destroy(&mut self, arena_slot: usize, zeroize: bool) {
        self.uses_arena = true;
        self.emit_load_local(arena_slot, "x0");
        self.ins(&format!("mov x1, #{}", if zeroize { 1 } else { 0 }));
        self.ins("bl Lqed_arena_destroy");
        self.emit_store_local(arena_slot, "xzr");
    }

    pub(super) fn emit_drop_ptr(&mut self, slot: usize, zero_bytes: Option<usize>) {
        let skip = self.next_label("drop_skip");
        self.emit_load_local(slot, "x0");
        self.ins(&format!("cbz x0, {}", skip));
        if let Some(n) = zero_bytes {
            if n > 0 {
                let zloop = self.next_label("zptr_loop");
                let zdone = self.next_label("zptr_done");
                self.ins("mov x9, x0");
                self.emit_load_imm("x10", n as i64);
                self.ins("add x10, x9, x10");
                self.line(&format!("{}:", zloop));
                self.ins("cmp x9, x10");
                self.ins(&format!("b.hs {}", zdone));
                self.ins("strb wzr, [x9], #1");
                self.ins(&format!("b {}", zloop));
                self.line(&format!("{}:", zdone));
            }
        }
        self.ins("bl _free");
        self.emit_store_local(slot, "xzr");
        self.line(&format!("{}:", skip));
    }

    pub(super) fn emit_drop_slice(&mut self, slot: usize, elem_size: usize, zeroize: bool) {
        let skip = self.next_label("dropsl_skip");
        self.emit_load_local(slot, "x0");
        self.ins(&format!("cbz x0, {}", skip));
        self.ins("str x0, [sp, #-16]!"); // save header ptr
        self.ins("ldr x9, [x0]"); // data ptr
        if zeroize {
            let zskip = self.next_label("zsl_skip");
            let zloop = self.next_label("zsl_loop");
            self.ins(&format!("cbz x9, {}", zskip));
            self.ins("ldr x10, [x0, #8]"); // len
            if elem_size == 8 {
                self.ins("lsl x10, x10, #3");
            }
            self.ins("mov x11, x9");
            self.ins("add x12, x11, x10");
            self.line(&format!("{}:", zloop));
            self.ins("cmp x11, x12");
            self.ins(&format!("b.hs {}", zskip));
            self.ins("strb wzr, [x11], #1");
            self.ins(&format!("b {}", zloop));
            self.line(&format!("{}:", zskip));
        }
        self.ins("mov x0, x9");
        self.ins("bl _free");
        self.ins("ldr x0, [sp], #16");
        if zeroize {
            self.ins("stp xzr, xzr, [x0]");
        }
        self.ins("bl _free");
        self.emit_store_local(slot, "xzr");
        self.line(&format!("{}:", skip));
    }

    pub(super) fn emit_arena_runtime_helpers(&mut self) {
        // Chunk header layout (24 bytes):
        //   [chunk + 0]  = prev_chunk
        //   [chunk + 8]  = cursor
        //   [chunk + 16] = capacity
        self.line(".p2align 2");
        self.line("Lqed_arena_alloc:");
        self.ins("stp x29, x30, [sp, #-16]!");
        self.ins("mov x29, sp");
        self.ins("stp x19, x20, [sp, #-16]!");
        self.ins("mov x19, x0"); // &arena_slot
        // Reserve 24 bytes for the header and up to 7 for alignment.
        self.emit_load_imm("x9", i64::MAX - 31);
        self.ins("cmp x1, x9");
        self.ins("b.ls Lqed_arena_size_ok");
        self.emit_trap_with_message("allocation size overflow");
        self.line("Lqed_arena_size_ok:");
        self.ins("mov x9, #8");
        self.ins("cmp x1, #8");
        self.ins("csel x1, x1, x9, ge");
        self.ins("add x20, x1, #7");
        self.ins("and x20, x20, #-8"); // aligned size >= 8

        // Fast path: bump cursor in current chunk
        self.ins("ldr x9, [x19]");
        self.ins("cbz x9, Lqed_arena_grow");
        self.ins("ldr x10, [x9, #8]"); // cursor
        self.ins("ldr x11, [x9, #16]"); // capacity
        self.ins("add x12, x10, x20");
        self.ins("cmp x12, x11");
        self.ins("b.hi Lqed_arena_grow"); // Two nonnegative i64 sizes fit in u64.
        self.ins("str x12, [x9, #8]");
        self.ins("add x0, x9, x10");
        self.ins("ldp x19, x20, [sp], #16");
        self.ins("ldp x29, x30, [sp], #16");
        self.ins("ret");

        // Slow path: allocate new chunk via calloc(1, max(65536, bytes + 24))
        self.line("Lqed_arena_grow:");
        self.ins("add x0, x20, #24");
        self.ins("movz x1, #0");
        self.ins("movk x1, #1, lsl #16"); // 65536
        self.ins("cmp x0, x1");
        self.ins("csel x1, x0, x1, gt");
        self.ins("str x1, [sp, #-16]!");
        self.ins("mov x0, #1");
        self.emit_checked_calloc();
        self.ins("ldr x1, [sp], #16");
        self.ins("ldr x9, [x19]");
        self.ins("str x9, [x0]"); // prev
        self.ins("add x10, x20, #24");
        self.ins("str x10, [x0, #8]"); // cursor
        self.ins("str x1, [x0, #16]"); // capacity
        self.ins("str x0, [x19]");
        self.ins("add x0, x0, #24");
        self.ins("ldp x19, x20, [sp], #16");
        self.ins("ldp x29, x30, [sp], #16");
        self.ins("ret");
        self.line("");

        self.line(".p2align 2");
        self.line("Lqed_arena_destroy:");
        self.ins("stp x29, x30, [sp, #-16]!");
        self.ins("mov x29, sp");
        self.ins("stp x19, x20, [sp, #-16]!");
        self.ins("mov x19, x0"); // cur chunk
        self.ins("mov x20, x1"); // zeroize flag
        self.line("Lqed_arena_dloop:");
        self.ins("cbz x19, Lqed_arena_ddone");
        self.ins("ldr x9, [x19]"); // prev
        self.ins("str x9, [sp, #-16]!");
        self.ins("cbz x20, Lqed_arena_dfree");
        self.ins("ldr x10, [x19, #16]"); // capacity (multiple of 8)
        self.ins("mov x11, #0");
        self.line("Lqed_arena_zloop:");
        self.ins("cmp x11, x10");
        self.ins("b.hs Lqed_arena_dfree");
        self.ins("str xzr, [x19, x11]");
        self.ins("add x11, x11, #8");
        self.ins("b Lqed_arena_zloop");
        self.line("Lqed_arena_dfree:");
        self.ins("mov x0, x19");
        self.ins("bl _free");
        self.ins("ldr x19, [sp], #16");
        self.ins("b Lqed_arena_dloop");
        self.line("Lqed_arena_ddone:");
        self.ins("ldp x19, x20, [sp], #16");
        self.ins("ldp x29, x30, [sp], #16");
        self.ins("ret");
        self.line("");
    }
}

/// Loads and stores of single values, each at its size in memory.
impl Codegen {
    fn load_mnemonic(ty: &Type) -> &'static str {
        match ty {
            Type::Float => "ldr d0",
            Type::F32 => "ldr s0",
            Type::U8 | Type::Narrow(Narrow::U8) => "ldrb w0",
            Type::Narrow(Narrow::I8) => "ldrsb x0",
            Type::Narrow(Narrow::I16) => "ldrsh x0",
            Type::Narrow(Narrow::U16) => "ldrh w0",
            Type::Narrow(Narrow::I32) => "ldrsw x0",
            Type::Narrow(Narrow::U32) => "ldr w0",
            _ => "ldr x0",
        }
    }

    fn store_mnemonic(ty: &Type) -> &'static str {
        match (ty, ty.elem_size_bytes()) {
            (Type::Float, _) => "str d0",
            (Type::F32, _) => "str s0",
            (_, 1) => "strb w0",
            (_, 2) => "strh w0",
            (_, 4) => "str w0",
            _ => "str x0",
        }
    }

    /// `[base + offset]`. May use x9 and x10.
    fn emit_access(&mut self, mnemonic: &str, ty: &Type, base: &str, offset: usize) {
        let size = ty.elem_size_bytes();
        if offset % size == 0 && offset / size <= 4095 {
            self.ins(&format!("{mnemonic}, [{base}, #{offset}]"));
        } else {
            self.emit_load_imm("x10", offset as i64);
            self.ins(&format!("add x9, {base}, x10"));
            self.ins(&format!("{mnemonic}, [x9]"));
        }
    }

    fn emit_indexed(&mut self, mnemonic: &str, ty: &Type, base: &str, index: &str) {
        match ty.elem_size_bytes() {
            1 => self.ins(&format!("{mnemonic}, [{base}, {index}]")),
            size => self.ins(&format!("{mnemonic}, [{base}, {index}, lsl #{}]", size.trailing_zeros())),
        }
    }

    /// Loads into `x0`, `d0` or `s0`.
    pub(super) fn emit_load_at(&mut self, ty: &Type, base: &str, offset: usize) {
        self.emit_access(Self::load_mnemonic(ty), ty, base, offset);
    }

    pub(super) fn emit_store_at(&mut self, ty: &Type, base: &str, offset: usize) {
        self.emit_access(Self::store_mnemonic(ty), ty, base, offset);
    }

    pub(super) fn emit_load_elem(&mut self, ty: &Type, base: &str, index: &str) {
        self.emit_indexed(Self::load_mnemonic(ty), ty, base, index);
    }

    pub(super) fn emit_store_elem(&mut self, ty: &Type, base: &str, index: &str) {
        self.emit_indexed(Self::store_mnemonic(ty), ty, base, index);
    }

    /// Extends the lowest bits of `x0`.
    pub(super) fn emit_narrow(&mut self, n: Narrow) {
        self.ins(match n {
            Narrow::U64 => return,
            Narrow::I8 => "sxtb x0, w0",
            Narrow::U8 => "uxtb w0, w0",
            Narrow::I16 => "sxth x0, w0",
            Narrow::U16 => "uxth w0, w0",
            Narrow::I32 => "sxtw x0, w0",
            Narrow::U32 => "mov w0, w0",
        });
    }
}
