use crate::opt::regalloc::SlotLoc;
use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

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

        // Reserve 16-byte-aligned workspace on stack
        if ws_bytes <= 4095 {
            self.ins(&format!("sub sp, sp, #{}", ws_bytes));
        } else {
            self.emit_load_imm("x9", ws_bytes as i64);
            self.ins("sub sp, sp, x9");
        }

        let mut buf_idx = 0usize;
        for (i, part) in parts.iter().enumerate() {
            let ptr_off = i * 16;
            let len_off = ptr_off + 8;
            self.emit_expr(part, slot_types);
            match part.ty {
                Type::Str => {
                    self.emit_sp_store("x0", ptr_off);
                    self.ins("bl _strlen");
                    self.emit_sp_store("x0", len_off);
                }
                Type::Bool => {
                    self.uses_bool_strs = true;
                    self.ins("adrp x1, Lqed_true@PAGE");
                    self.ins("add x1, x1, Lqed_true@PAGEOFF");
                    self.ins("adrp x2, Lqed_false@PAGE");
                    self.ins("add x2, x2, Lqed_false@PAGEOFF");
                    self.ins("cmp x0, #0");
                    self.ins("csel x9, x1, x2, ne");
                    self.ins("mov x10, #4");
                    self.ins("mov x11, #5");
                    self.ins("csel x10, x10, x11, ne");
                    self.emit_sp_store("x9", ptr_off);
                    self.emit_sp_store("x10", len_off);
                }
                Type::Int | Type::U8 | Type::Enum(_, _) => {
                    self.uses_fmt_int = true;
                    let boff = bufs_base + buf_idx * 32;
                    buf_idx += 1;
                    self.emit_sp_addr("x9", boff);
                    self.emit_sp_store("x9", ptr_off);
                    // Darwin variadic snprintf(buf, 32, "%lld", val): variadic arg on stack
                    self.ins("sub sp, sp, #16");
                    self.ins("str x0, [sp]");
                    self.ins("mov x0, x9");
                    self.ins("mov x1, #32");
                    self.ins("adrp x2, Lqed_fmt_int@PAGE");
                    self.ins("add x2, x2, Lqed_fmt_int@PAGEOFF");
                    self.ins("bl _snprintf");
                    self.ins("add sp, sp, #16");
                    self.ins("sxtw x0, w0");
                    self.emit_sp_store("x0", len_off);
                }
                Type::Float => {
                    self.uses_fmt_flt = true;
                    let boff = bufs_base + buf_idx * 32;
                    buf_idx += 1;
                    self.emit_sp_addr("x9", boff);
                    self.emit_sp_store("x9", ptr_off);
                    self.ins("sub sp, sp, #16");
                    self.ins("str d0, [sp]");
                    self.ins("mov x0, x9");
                    self.ins("mov x1, #32");
                    self.ins("adrp x2, Lqed_fmt_flt@PAGE");
                    self.ins("add x2, x2, Lqed_fmt_flt@PAGEOFF");
                    self.ins("bl _snprintf");
                    self.ins("add sp, sp, #16");
                    self.ins("sxtw x0, w0");
                    self.emit_sp_store("x0", len_off);
                }
                Type::Ptr | Type::Pointer(_) | Type::Slice(_) | Type::Fn { .. } | Type::Null => {
                    self.uses_fmt_ptr = true;
                    let boff = bufs_base + buf_idx * 32;
                    buf_idx += 1;
                    self.emit_sp_addr("x9", boff);
                    self.emit_sp_store("x9", ptr_off);
                    self.ins("sub sp, sp, #16");
                    self.ins("str x0, [sp]");
                    self.ins("mov x0, x9");
                    self.ins("mov x1, #32");
                    self.ins("adrp x2, Lqed_fmt_ptr@PAGE");
                    self.ins("add x2, x2, Lqed_fmt_ptr@PAGEOFF");
                    self.ins("bl _snprintf");
                    self.ins("add sp, sp, #16");
                    self.ins("sxtw x0, w0");
                    self.emit_sp_store("x0", len_off);
                }
                Type::Void | Type::CInt32 | Type::Struct(_, _) | Type::Generic(_, _, _) => {
                    unreachable!()
                }
            }
        }

        // Sum total length + 1 for NUL terminator
        self.ins("mov x1, #1");
        let overflow = self.next_label("str_size_overflow");
        let ok = self.next_label("str_size_ok");
        for i in 0..k {
            self.emit_sp_load("x9", i * 16 + 8);
            self.ins("adds x1, x1, x9");
            self.ins(&format!("b.cs {}", overflow));
            self.ins(&format!("b.mi {}", overflow));
        }
        self.ins(&format!("b {}", ok));
        self.line(&format!("{}:", overflow));
        self.emit_trap_with_message("allocation size overflow");
        self.line(&format!("{}:", ok));

        // Allocate final string buffer (arena or calloc)
        if let Some(a_slot) = arena_slot {
            self.emit_arena_alloc_call(a_slot);
        } else {
            self.ins("mov x0, #1");
            self.emit_checked_calloc();
        }
        self.emit_sp_store("x0", dst_off);
        self.emit_sp_store("x0", cur_off);

        // Copy each part sequentially
        for i in 0..k {
            self.emit_sp_load("x0", cur_off);
            self.emit_sp_load("x1", i * 16);
            self.emit_sp_load("x2", i * 16 + 8);
            self.ins("bl _memcpy");
            self.emit_sp_load("x9", cur_off);
            self.emit_sp_load("x10", i * 16 + 8);
            self.ins("add x9, x9, x10");
            self.emit_sp_store("x9", cur_off);
        }
        self.emit_sp_load("x9", cur_off);
        self.ins("strb wzr, [x9]");
        self.emit_sp_load("x0", dst_off);

        if ws_bytes <= 4095 {
            self.ins(&format!("add sp, sp, #{}", ws_bytes));
        } else {
            self.emit_load_imm("x9", ws_bytes as i64);
            self.ins("add sp, sp, x9");
        }
    }

    fn emit_sp_addr(&mut self, dst: &str, off: usize) {
        if off == 0 {
            self.ins(&format!("mov {}, sp", dst));
        } else if off <= 4095 {
            self.ins(&format!("add {}, sp, #{}", dst, off));
        } else {
            self.emit_load_imm("x10", off as i64);
            self.ins(&format!("add {}, sp, x10", dst));
        }
    }

    fn emit_sp_store(&mut self, src: &str, off: usize) {
        if off <= 32760 && off % 8 == 0 {
            self.ins(&format!("str {}, [sp, #{}]", src, off));
        } else {
            self.emit_load_imm("x11", off as i64);
            self.ins(&format!("str {}, [sp, x11]", src));
        }
    }

    fn emit_sp_load(&mut self, dst: &str, off: usize) {
        if off <= 32760 && off % 8 == 0 {
            self.ins(&format!("ldr {}, [sp, #{}]", dst, off));
        } else {
            self.emit_load_imm("x11", off as i64);
            self.ins(&format!("ldr {}, [sp, x11]", dst));
        }
    }
}
