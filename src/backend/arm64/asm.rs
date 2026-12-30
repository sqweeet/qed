use crate::backend::frame::is_word_field;
use std::fmt::Write;

use crate::opt::regalloc::SlotLoc;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::Codegen;

impl Codegen {
    pub(super) fn line(&mut self, s: &str) {
        self.text.push_str(s);
        self.text.push('\n');
    }

    pub(super) fn ins(&mut self, s: &str) {
        self.text.push_str("    ");
        self.text.push_str(s);
        self.text.push('\n');
    }

    pub(super) fn next_label(&mut self, prefix: &str) -> String {
        let id = self.label_counter;
        self.label_counter += 1;
        format!("L{}_{}", prefix, id)
    }

    pub(super) fn intern_string(&mut self, s: &str) -> String {
        if let Some(&id) = self.string_map.get(s) {
            return format!("Lqed_str_{}", id);
        }
        let id = self.strings.len();
        self.strings.push(s.to_string());
        self.string_map.insert(s.to_string(), id);
        format!("Lqed_str_{}", id)
    }

    pub(super) fn emit_print_cstr_literal(&mut self, text: &str) {
        self.uses_fmt_str = true;
        let lbl = self.intern_string(text);
        self.ins(&format!("adrp x1, {}@PAGE", lbl));
        self.ins(&format!("add x1, x1, {}@PAGEOFF", lbl));
        self.ins("sub sp, sp, #16");
        self.ins("str x1, [sp]");
        self.ins("adrp x0, Lqed_fmt_str@PAGE");
        self.ins("add x0, x0, Lqed_fmt_str@PAGEOFF");
        self.ins("bl _printf");
        self.ins("add sp, sp, #16");
    }

    pub(super) fn emit_trap_with_message(&mut self, msg: &str) {
        self.emit_failure(Some(&format!("RUNTIME CONTRACT VIOLATION: {msg}\n")));
    }

    /// Ends the program, or the work of an `attempt`. Without a text the
    /// message is already out.
    pub(super) fn emit_failure(&mut self, text: Option<&str>) {
        if self.contained {
            match text {
                Some(text) => {
                    let label = self.intern_string(text);
                    self.ins(&format!("adrp x0, {label}@PAGE"));
                    self.ins(&format!("add x0, x0, {label}@PAGEOFF"));
                }
                None => self.ins("mov x0, #0"),
            }
            self.ins("bl _qed_thread_fail");
            return;
        }
        if let Some(text) = text {
            let label = self.intern_string(text);
            self.ins(&format!("adrp x0, {label}@PAGE"));
            self.ins(&format!("add x0, x0, {label}@PAGEOFF"));
            self.ins("bl _qed_rt_fail");
            return;
        }
        self.ins("mov x0, #1");
        self.ins("bl _exit");
    }

    pub(super) fn emit_frame_addr(&mut self, dst: &str, off: i64) {
        if off == 0 {
            self.ins(&format!("mov {}, x29", dst));
        } else if off > 0 {
            if off <= 4095 {
                self.ins(&format!("add {}, x29, #{}", dst, off));
            } else {
                self.emit_load_imm("x10", off);
                self.ins(&format!("add {}, x29, x10", dst));
            }
        } else {
            let pos = -off;
            if pos <= 4095 {
                self.ins(&format!("sub {}, x29, #{}", dst, pos));
            } else {
                self.emit_load_imm("x10", pos);
                self.ins(&format!("sub {}, x29, x10", dst));
            }
        }
    }

    pub(super) fn emit_struct_slot_addr(&mut self, slot: usize, dst: &str) {
        let rel = self
            .cur_struct_slot_rels
            .get(slot)
            .and_then(|r| *r)
            .unwrap_or(0);
        self.emit_frame_addr(dst, self.cur_extra_base + rel as i64);
    }

    pub(super) fn emit_expr_scratch_addr(&mut self, expr: &TExpr, dst: &str) {
        let key = expr as *const TExpr as usize;
        let rel = self
            .cur_expr_scratch
            .get(&key)
            .map(|(r, _)| *r)
            .unwrap_or(0);
        self.emit_frame_addr(dst, self.cur_extra_base + rel as i64);
    }

    /// Inline aggregate copies must preserve leaf locals x12..x15 and all
    /// remaining incoming arguments, including x8 when sret shifts them.
    pub(super) fn emit_copy_bytes(&mut self, dst: &str, src: &str, size: usize) {
        debug_assert!(!matches!(src, "x10" | "x11") && !matches!(dst, "x10" | "x11"));
        let mut off = 0usize;
        // Paired offsets are signed seven-bit multiples of eight.
        while off + 16 <= size && off <= 504 {
            self.ins(&format!("ldp x10, x11, [{}, #{}]", src, off));
            self.ins(&format!("stp x10, x11, [{}, #{}]", dst, off));
            off += 16;
        }
        while off < size {
            // The offset of a byte has the smallest range.
            let offset = if off <= 4088 {
                format!("#{off}")
            } else {
                self.emit_load_imm("x11", off as i64);
                "x11".to_string()
            };
            // An extern struct may end with less than a word.
            let (suffix, part, bytes) = match size - off {
                8.. => ("", "x10", 8),
                4.. => ("", "w10", 4),
                2.. => ("h", "w10", 2),
                _ => ("b", "w10", 1),
            };
            self.ins(&format!("ldr{suffix} {part}, [{src}, {offset}]"));
            self.ins(&format!("str{suffix} {part}, [{dst}, {offset}]"));
            off += bytes;
        }
    }

    pub(super) fn stack_slot_offset(&self, spill_idx: usize) -> i64 {
        if self.cur_use_pos_frame {
            16 + self.cur_save_total as i64 + (spill_idx as i64) * 8
        } else {
            -(self.cur_save_total as i64) - ((spill_idx as i64 + 1) * 8)
        }
    }

    pub(super) fn emit_load_local(&mut self, slot: usize, dst_reg: &str) {
        match self.cur_plan.loc(slot) {
            SlotLoc::Reg(r) => {
                if r != dst_reg {
                    if dst_reg.starts_with('d') {
                        self.ins(&format!("fmov {}, {}", dst_reg, r));
                    } else {
                        self.ins(&format!("mov {}, {}", dst_reg, r));
                    }
                }
            }
            SlotLoc::Stack(spill_idx) => {
                let off = self.stack_slot_offset(spill_idx);
                if off >= 0 && off % 8 == 0 && off <= 32760 {
                    self.ins(&format!("ldr {}, [x29, #{}]", dst_reg, off));
                } else if (-256..=255).contains(&off) {
                    self.ins(&format!("ldur {}, [x29, #{}]", dst_reg, off));
                } else {
                    let pos = -off;
                    if pos <= 4095 {
                        self.ins(&format!("sub x9, x29, #{}", pos));
                    } else {
                        self.emit_load_imm("x9", pos);
                        self.ins("sub x9, x29, x9");
                    }
                    self.ins(&format!("ldr {}, [x9]", dst_reg));
                }
            }
            SlotLoc::Unused => {
                if dst_reg.starts_with('d') {
                    self.ins(&format!("fmov {}, xzr", dst_reg));
                } else {
                    self.ins(&format!("mov {}, #0", dst_reg));
                }
            }
        }
    }

    pub(super) fn emit_store_local(&mut self, slot: usize, src_reg: &str) {
        match self.cur_plan.loc(slot) {
            SlotLoc::Reg(r) => {
                if r != src_reg {
                    if r.starts_with('d') {
                        self.ins(&format!("fmov {}, {}", r, src_reg));
                    } else {
                        self.ins(&format!("mov {}, {}", r, src_reg));
                    }
                }
            }
            SlotLoc::Stack(spill_idx) => {
                let off = self.stack_slot_offset(spill_idx);
                if off >= 0 && off % 8 == 0 && off <= 32760 {
                    self.ins(&format!("str {}, [x29, #{}]", src_reg, off));
                } else if (-256..=255).contains(&off) {
                    self.ins(&format!("stur {}, [x29, #{}]", src_reg, off));
                } else {
                    let pos = -off;
                    if pos <= 4095 {
                        self.ins(&format!("sub x9, x29, #{}", pos));
                    } else {
                        self.emit_load_imm("x9", pos);
                        self.ins("sub x9, x29, x9");
                    }
                    self.ins(&format!("str {}, [x9]", src_reg));
                }
            }
            SlotLoc::Unused => {}
        }
    }

    /// Returns true if `val` is a contiguous run of 1..=63 set bits (always valid ARM64 logical imm).
    pub(super) fn is_arm64_bitmask_imm(val: i64) -> bool {
        let u = val as u64;
        if u == 0 || u == u64::MAX {
            return false;
        }
        let shifted = u >> u.trailing_zeros();
        (shifted & shifted.wrapping_add(1)) == 0
    }

    pub(super) fn emit_load_imm(&mut self, reg: &str, val: i64) {
        if (0..=65535).contains(&val) {
            self.ins(&format!("movz {}, #{}", reg, val));
            return;
        }
        if (-65536..0).contains(&val) {
            let inv = (!val as u64) & 0xffff;
            self.ins(&format!("movn {}, #{}", reg, inv));
            return;
        }
        let bits = val as u64;
        let c0 = bits & 0xffff;
        let c1 = (bits >> 16) & 0xffff;
        let c2 = (bits >> 32) & 0xffff;
        let c3 = (bits >> 48) & 0xffff;

        self.ins(&format!("movz {}, #{}", reg, c0));
        if c1 != 0 {
            self.ins(&format!("movk {}, #{}, lsl #16", reg, c1));
        }
        if c2 != 0 {
            self.ins(&format!("movk {}, #{}, lsl #32", reg, c2));
        }
        if c3 != 0 {
            self.ins(&format!("movk {}, #{}, lsl #48", reg, c3));
        }
    }

    /// Loads an f64 literal into `dreg` using single-instruction `fmov` where possible,
    /// using `x9` (never `x0`) as scratch for arbitrary bit patterns.
    pub(super) fn emit_load_flt_imm(&mut self, dreg: &str, val: f64) {
        let bits = val.to_bits();
        if bits == 0 {
            self.ins(&format!("fmov {}, xzr", dreg));
            return;
        }
        let imm_str = match bits {
            0x3ff0_0000_0000_0000 => Some("1.0"),
            0xbff0_0000_0000_0000 => Some("-1.0"),
            0x4000_0000_0000_0000 => Some("2.0"),
            0xc000_0000_0000_0000 => Some("-2.0"),
            0x3fe0_0000_0000_0000 => Some("0.5"),
            0xbfe0_0000_0000_0000 => Some("-0.5"),
            0x3fd0_0000_0000_0000 => Some("0.25"),
            0xbfd0_0000_0000_0000 => Some("-0.25"),
            0x3fc0_0000_0000_0000 => Some("0.125"),
            0x4008_0000_0000_0000 => Some("3.0"),
            0x4010_0000_0000_0000 => Some("4.0"),
            0x4020_0000_0000_0000 => Some("8.0"),
            0x4024_0000_0000_0000 => Some("10.0"),
            0x4030_0000_0000_0000 => Some("16.0"),
            0x3ff8_0000_0000_0000 => Some("1.5"),
            0x3fe8_0000_0000_0000 => Some("0.75"),
            _ => None,
        };
        if let Some(s) = imm_str {
            self.ins(&format!("fmov {}, #{}", dreg, s));
            return;
        }
        self.emit_load_imm("x9", bits as i64);
        self.ins(&format!("fmov {}, x9", dreg));
    }

    /// Resolves a trivial integer/pointer operand into a register without touching `x0`
    /// (returns the local's own register directly with 0 instructions if register-allocated).
    pub(super) fn resolve_int_atom(&mut self, expr: &TExpr, scratch: &str) -> Option<String> {
        match &expr.kind {
            TExprKind::LoadLocal(slot) => {
                if expr.ty.is_float() {
                    return None;
                }
                if expr.ty.is_value_aggregate(&self.layouts) {
                    // A value aggregate local's operand is the address of its
                    // inline frame storage, not a scalar loaded from that slot.
                    self.emit_struct_slot_addr(*slot, scratch);
                    return Some(scratch.to_string());
                }
                if let Some(r) = self.cur_plan.reg_of(*slot) {
                    Some(r.to_string())
                } else {
                    self.emit_load_local(*slot, scratch);
                    Some(scratch.to_string())
                }
            }
            TExprKind::IntLit(v) => {
                self.emit_load_imm(scratch, *v);
                Some(scratch.to_string())
            }
            TExprKind::BoolLit(b) => {
                self.ins(&format!("mov {}, #{}", scratch, if *b { 1 } else { 0 }));
                Some(scratch.to_string())
            }
            TExprKind::NullLit => {
                self.ins(&format!("mov {}, #0", scratch));
                Some(scratch.to_string())
            }
            _ => None,
        }
    }

    /// Evaluates a simple call-free integer expression directly into `dst` (or returns its own
    /// register if `LoadLocal` in a reg). Uses ONLY `dst`, `tmp`, and `x9` — never touches `x0` or `sp`.
    pub(super) fn resolve_simple_int(
        &mut self,
        expr: &TExpr,
        dst: &str,
        tmp: &str,
    ) -> Option<String> {
        if !self.can_resolve_simple_int(expr) {
            return None;
        }
        if let Some(r) = self.resolve_int_atom(expr, dst) {
            return Some(r);
        }
        match &expr.kind {
            TExprKind::Unary { op, expr: inner } if inner.ty == Type::Int => {
                let src = self.resolve_int_atom(inner, dst)?;
                match op {
                    UnaryOp::Neg => self.ins(&format!("neg {}, {}", dst, src)),
                    UnaryOp::BitNot => self.ins(&format!("mvn {}, {}", dst, src)),
                    UnaryOp::Not => self.ins(&format!("eor {}, {}, #1", dst, src)),
                }
                Some(dst.to_string())
            }
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty,
            } if is_word_field(field_ty)
                && !field_ty.is_value_aggregate(&self.layouts)
                && *offset % 8 == 0
                && *offset <= 32760 =>
            {
                let breg = self.resolve_int_atom(base, dst)?;
                self.ins(&format!("ldr {}, [{}, #{}]", dst, breg, offset));
                Some(dst.to_string())
            }
            TExprKind::SliceLen { slice } => {
                let sreg = self.resolve_int_atom(slice, dst)?;
                self.ins(&format!("ldr {}, [{}, #8]", dst, sreg));
                Some(dst.to_string())
            }
            TExprKind::SlicePtr { slice } => {
                let sreg = self.resolve_int_atom(slice, dst)?;
                self.ins(&format!("ldr {}, [{}]", dst, sreg));
                Some(dst.to_string())
            }
            TExprKind::Binary { op, lhs, rhs, .. } if lhs.ty == Type::Int => {
                // Allow 1-level nested LHS like `i * n + k` or `j * 2 + 1`
                if let Some(lreg) = self.resolve_int_atom_or_mul_shift(lhs, dst, tmp) {
                    if let TExprKind::IntLit(imm) = rhs.kind {
                        match op {
                            BinOp::Add if (0..=4095).contains(&imm) => {
                                self.ins(&format!("add {}, {}, #{}", dst, lreg, imm));
                                return Some(dst.to_string());
                            }
                            BinOp::Sub if (0..=4095).contains(&imm) => {
                                self.ins(&format!("sub {}, {}, #{}", dst, lreg, imm));
                                return Some(dst.to_string());
                            }
                            BinOp::Shl if (0..64).contains(&imm) => {
                                self.ins(&format!("lsl {}, {}, #{}", dst, lreg, imm));
                                return Some(dst.to_string());
                            }
                            BinOp::Shr if (0..64).contains(&imm) => {
                                self.ins(&format!("asr {}, {}, #{}", dst, lreg, imm));
                                return Some(dst.to_string());
                            }
                            BinOp::UShr if (0..64).contains(&imm) => {
                                self.ins(&format!("lsr {}, {}, #{}", dst, lreg, imm));
                                return Some(dst.to_string());
                            }
                            BinOp::BitAnd if Self::is_arm64_bitmask_imm(imm) => {
                                self.ins(&format!("and {}, {}, #{}", dst, lreg, imm));
                                return Some(dst.to_string());
                            }
                            BinOp::BitOr if Self::is_arm64_bitmask_imm(imm) => {
                                self.ins(&format!("orr {}, {}, #{}", dst, lreg, imm));
                                return Some(dst.to_string());
                            }
                            BinOp::BitXor if Self::is_arm64_bitmask_imm(imm) => {
                                self.ins(&format!("eor {}, {}, #{}", dst, lreg, imm));
                                return Some(dst.to_string());
                            }
                            _ => {}
                        }
                    }
                    if let Some(rreg) = self.resolve_int_atom(rhs, tmp) {
                        let mnem = match op {
                            BinOp::Add => Some("add"),
                            BinOp::Sub => Some("sub"),
                            BinOp::Mul => Some("mul"),
                            BinOp::BitAnd => Some("and"),
                            BinOp::BitOr => Some("orr"),
                            BinOp::BitXor => Some("eor"),
                            BinOp::Shl => Some("lsl"),
                            BinOp::Shr => Some("asr"),
                            BinOp::UShr => Some("lsr"),
                            _ => None,
                        };
                        if let Some(m) = mnem {
                            self.ins(&format!("{} {}, {}, {}", m, dst, lreg, rreg));
                            return Some(dst.to_string());
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn can_resolve_int_atom_or_mul_shift(&self, expr: &TExpr) -> bool {
        if Self::is_simple_int_atom(expr) {
            return true;
        }
        if let TExprKind::Binary { op, lhs, rhs, .. } = &expr.kind {
            if lhs.ty != Type::Int || !Self::is_simple_int_atom(lhs) {
                return false;
            }
            if let TExprKind::IntLit(imm) = rhs.kind {
                if *op == BinOp::Shl && (0..64).contains(&imm) {
                    return true;
                }
                if matches!(op, BinOp::Add | BinOp::Sub) && (0..=4095).contains(&imm) {
                    return true;
                }
            }
            return matches!(
                op,
                BinOp::Mul | BinOp::Add | BinOp::Sub | BinOp::Shl
            ) && Self::is_simple_int_atom(rhs);
        }
        false
    }

    fn resolve_int_atom_or_mul_shift(
        &mut self,
        expr: &TExpr,
        dst: &str,
        tmp: &str,
    ) -> Option<String> {
        if !self.can_resolve_int_atom_or_mul_shift(expr) {
            return None;
        }
        if let Some(r) = self.resolve_int_atom(expr, dst) {
            return Some(r);
        }
        if let TExprKind::Binary { op, lhs, rhs, .. } = &expr.kind {
            if lhs.ty == Type::Int {
                let lreg = self.resolve_int_atom(lhs, dst)?;
                if let TExprKind::IntLit(imm) = rhs.kind {
                    if *op == BinOp::Shl && (0..64).contains(&imm) {
                        self.ins(&format!("lsl {}, {}, #{}", dst, lreg, imm));
                        return Some(dst.to_string());
                    }
                    if *op == BinOp::Add && (0..=4095).contains(&imm) {
                        self.ins(&format!("add {}, {}, #{}", dst, lreg, imm));
                        return Some(dst.to_string());
                    }
                    if *op == BinOp::Sub && (0..=4095).contains(&imm) {
                        self.ins(&format!("sub {}, {}, #{}", dst, lreg, imm));
                        return Some(dst.to_string());
                    }
                }
                let rreg = self.resolve_int_atom(rhs, tmp)?;
                match op {
                    BinOp::Mul => {
                        self.ins(&format!("mul {}, {}, {}", dst, lreg, rreg));
                        return Some(dst.to_string());
                    }
                    BinOp::Add => {
                        self.ins(&format!("add {}, {}, {}", dst, lreg, rreg));
                        return Some(dst.to_string());
                    }
                    BinOp::Sub => {
                        self.ins(&format!("sub {}, {}, {}", dst, lreg, rreg));
                        return Some(dst.to_string());
                    }
                    BinOp::Shl => {
                        self.ins(&format!("lsl {}, {}, {}", dst, lreg, rreg));
                        return Some(dst.to_string());
                    }
                    _ => {}
                }
            }
        }
        None
    }

    /// Resolves a simple float operand directly into a D-register without touching `d0` or `sp`.
    /// Uses only `d_scratch`, `x9`, `x10`, `x11`.
    pub(super) fn resolve_simple_flt(&mut self, expr: &TExpr, d_scratch: &str) -> Option<String> {
        if !self.can_resolve_simple_flt(expr) {
            return None;
        }
        match &expr.kind {
            TExprKind::LoadLocal(slot) => {
                if let Some(r) = self.cur_plan.reg_of(*slot) {
                    Some(r.to_string())
                } else {
                    self.emit_load_local(*slot, d_scratch);
                    Some(d_scratch.to_string())
                }
            }
            TExprKind::Binary { .. } => self.emit_loop_product(expr).map(String::from),
            TExprKind::FloatLit(v) => {
                if let Some(reg) = self.loop_literal(*v) {
                    return Some(reg.into());
                }
                self.emit_load_flt_imm(d_scratch, *v);
                Some(d_scratch.to_string())
            }
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty: Type::Float,
            } if *offset % 8 == 0 && *offset <= 32760 => {
                let breg = self.resolve_int_atom(base, "x10")?;
                self.ins(&format!("ldr {}, [{}, #{}]", d_scratch, breg, offset));
                Some(d_scratch.to_string())
            }
            TExprKind::IndexLoad {
                base,
                index,
                elem_ty: Type::Float,
                is_slice,
                check_bounds: false,
            } => {
                if !self.can_resolve_base_and_idx(base, index) {
                    return None;
                }
                let breg = self.resolve_simple_base(base, "x11")?;
                let base_ptr = if *is_slice {
                    self.ins(&format!("ldr x11, [{}]", breg));
                    "x11".to_string()
                } else {
                    breg
                };
                if let TExprKind::IntLit(k) = index.kind {
                    if (0..=4095).contains(&k) {
                        self.ins(&format!("ldr {}, [{}, #{}]", d_scratch, base_ptr, k * 8));
                        return Some(d_scratch.to_string());
                    }
                }
                let ireg = self.resolve_simple_int(index, "x10", "x9")?;
                self.ins(&format!("ldr {}, [{}, {}, lsl #3]", d_scratch, base_ptr, ireg));
                Some(d_scratch.to_string())
            }
            _ => None,
        }
    }

    pub(super) fn can_resolve_base_and_idx(&self, base: &TExpr, index: &TExpr) -> bool {
        let base_ok = match &base.kind {
            TExprKind::LoadLocal(_) => Self::is_simple_int_atom(base),
            TExprKind::FieldLoad {
                base: inner,
                offset,
                field_ty,
            } => {
                is_word_field(field_ty)
                    && !field_ty.is_value_aggregate(&self.layouts)
                    && *offset % 8 == 0
                    && *offset <= 32760
                    && matches!(inner.kind, TExprKind::LoadLocal(_))
                    && Self::is_simple_int_atom(inner)
            }
            _ => false,
        };
        base_ok && self.is_simple_int_expr(index)
    }

    pub(super) fn can_resolve_simple_base(&self, base: &TExpr) -> bool {
        match &base.kind {
            TExprKind::LoadLocal(_) => Self::is_simple_int_atom(base),
            TExprKind::FieldLoad {
                base: inner,
                offset,
                field_ty,
            } => {
                is_word_field(field_ty)
                    && !field_ty.is_value_aggregate(&self.layouts)
                    && *offset % 8 == 0
                    && *offset <= 32760
                    && Self::is_simple_int_atom(inner)
            }
            _ => false,
        }
    }

    pub(super) fn resolve_simple_base(&mut self, base: &TExpr, scratch: &str) -> Option<String> {
        if !self.can_resolve_simple_base(base) {
            return None;
        }
        match &base.kind {
            TExprKind::LoadLocal(_) => self.resolve_int_atom(base, scratch),
            TExprKind::FieldLoad {
                base: inner,
                offset,
                field_ty,
            } if is_word_field(field_ty)
                && !field_ty.is_value_aggregate(&self.layouts)
                && *offset % 8 == 0
                && *offset <= 32760 =>
            {
                let b = self.resolve_int_atom(inner, scratch)?;
                self.ins(&format!("ldr {}, [{}, #{}]", scratch, b, offset));
                Some(scratch.to_string())
            }
            _ => None,
        }
    }

    pub(super) fn is_simple_int_atom(expr: &TExpr) -> bool {
        match &expr.kind {
            TExprKind::LoadLocal(_) => !expr.ty.is_float(),
            TExprKind::IntLit(_) | TExprKind::BoolLit(_) | TExprKind::NullLit => true,
            _ => false,
        }
    }

    pub(super) fn can_resolve_simple_int(&self, expr: &TExpr) -> bool {
        if Self::is_simple_int_atom(expr) {
            return true;
        }
        match &expr.kind {
            TExprKind::Unary { expr: i, .. } => i.ty == Type::Int && Self::is_simple_int_atom(i),
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty,
            } => {
                is_word_field(field_ty)
                    && !field_ty.is_value_aggregate(&self.layouts)
                    && *offset % 8 == 0
                    && *offset <= 32760
                    && Self::is_simple_int_atom(base)
            }
            TExprKind::SliceLen { slice } | TExprKind::SlicePtr { slice } => {
                Self::is_simple_int_atom(slice)
            }
            TExprKind::Binary { op, lhs, rhs, .. } if lhs.ty == Type::Int => {
                let op_ok = matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor
                        | BinOp::Shl
                        | BinOp::Shr
                        | BinOp::UShr
                );
                if !op_ok || !self.can_resolve_int_atom_or_mul_shift(lhs) {
                    return false;
                }
                if let TExprKind::IntLit(imm) = rhs.kind {
                    let imm_ok = match op {
                        BinOp::Add | BinOp::Sub => (0..=4095).contains(&imm),
                        BinOp::Shl | BinOp::Shr | BinOp::UShr => (0..64).contains(&imm),
                        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                            Self::is_arm64_bitmask_imm(imm)
                        }
                        _ => false,
                    };
                    if imm_ok {
                        return true;
                    }
                }
                Self::is_simple_int_atom(rhs)
            }
            _ => false,
        }
    }

    pub(super) fn is_simple_int_expr(&self, expr: &TExpr) -> bool {
        self.can_resolve_simple_int(expr)
    }

    pub(super) fn can_resolve_simple_flt(&self, expr: &TExpr) -> bool {
        match &expr.kind {
            TExprKind::LoadLocal(_) => expr.ty.is_float(),
            TExprKind::FloatLit(_) => true,
            TExprKind::Binary { .. } => self.has_loop_product(expr),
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
            } => {
                self.can_resolve_base_and_idx(base, index)
                    && self.can_resolve_simple_base(base)
                    && self.can_resolve_simple_int(index)
            }
            _ => false,
        }
    }
}

pub(super) fn escape_asm_string(s: &str) -> String {
    let mut out = String::new();
    for &b in s.as_bytes() {
        match b {
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            b'\r' => out.push_str("\\r"),
            0x20..=0x7E => out.push(b as char),
            other => {
                write!(out, "\\{:03o}", other).unwrap();
            }
        }
    }
    out
}
