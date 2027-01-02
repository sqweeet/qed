use crate::backend::frame::is_word_field;
use std::fmt::Write;

use crate::opt::regalloc::SlotLoc;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type};

use super::Codegen;

/// PE/COFF object symbols carry no leading underscore (unlike Mach-O); hidden
/// functions use a `.Lfn_` prefix so `strip` removes them as local labels.
pub(super) fn coff_sym(sym: &str) -> String {
    if sym.starts_with("Lfn_") {
        format!(".{}", sym)
    } else {
        sym.strip_prefix('_').unwrap_or(sym).to_string()
    }
}

/// The part of a 64-bit register with that many bytes.
fn sized_reg(reg: &str, bytes: usize) -> String {
    match (reg, bytes) {
        (_, 8) => reg.to_string(),
        ("rax", 4) => "eax".into(),
        ("rax", 2) => "ax".into(),
        ("rax", 1) => "al".into(),
        ("r10", 4) => "r10d".into(),
        ("r10", 2) => "r10w".into(),
        ("r10", 1) => "r10b".into(),
        _ => unreachable!("no part of {reg} is used for copies"),
    }
}

impl Codegen {
    /// An instruction that names a C symbol, in AT&T syntax. In Intel syntax
    /// `call far` is another instruction, and `rax` or `offset` are not names.
    pub(super) fn foreign(&mut self, ins: &str) {
        self.line(".att_syntax prefix");
        self.ins(ins);
        self.line(".intel_syntax noprefix");
    }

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
        format!(".L{}_{}", prefix, id)
    }

    pub(super) fn intern_string(&mut self, s: &str) -> String {
        if let Some(&id) = self.string_map.get(s) {
            return format!(".Lqed_str_{}", id);
        }
        let id = self.strings.len();
        self.strings.push(s.to_string());
        self.string_map.insert(s.to_string(), id);
        format!(".Lqed_str_{}", id)
    }

    pub(super) fn stack_slot_offset(&self, spill_idx: usize) -> i64 {
        -((self.cur_saved_count as i64 + spill_idx as i64 + 1) * 8)
    }

    pub(super) fn emit_load_local_int(&mut self, slot: usize, dst_reg: &str) {
        match self.cur_plan.loc(slot) {
            SlotLoc::Reg(r) => {
                if r != dst_reg {
                    self.ins(&format!("mov {}, {}", dst_reg, r));
                }
            }
            SlotLoc::Stack(spill_idx) => {
                let off = self.stack_slot_offset(spill_idx);
                self.ins(&format!("mov {}, qword ptr [rbp {}]", dst_reg, off));
            }
            SlotLoc::Unused => self.ins(&format!("xor {}, {}", dst_reg, dst_reg)),
        }
    }

    pub(super) fn emit_store_local_int(&mut self, slot: usize, src_reg: &str) {
        match self.cur_plan.loc(slot) {
            SlotLoc::Reg(r) => {
                if r != src_reg {
                    self.ins(&format!("mov {}, {}", r, src_reg));
                }
            }
            SlotLoc::Stack(spill_idx) => {
                let off = self.stack_slot_offset(spill_idx);
                self.ins(&format!("mov qword ptr [rbp {}], {}", off, src_reg));
            }
            SlotLoc::Unused => {}
        }
    }

    pub(super) fn emit_load_local_flt(&mut self, slot: usize, dst_xmm: &str) {
        match self.cur_plan.loc(slot) {
            SlotLoc::Reg(r) => {
                if r != dst_xmm {
                    self.ins(&format!("movapd {}, {}", dst_xmm, r));
                }
            }
            SlotLoc::Stack(spill_idx) => {
                let off = self.stack_slot_offset(spill_idx);
                self.ins(&format!("movsd {}, qword ptr [rbp {}]", dst_xmm, off));
            }
            SlotLoc::Unused => self.ins(&format!("xorpd {}, {}", dst_xmm, dst_xmm)),
        }
    }

    pub(super) fn emit_store_local_flt(&mut self, slot: usize, src_xmm: &str) {
        match self.cur_plan.loc(slot) {
            SlotLoc::Reg(r) => {
                if r != src_xmm {
                    self.ins(&format!("movapd {}, {}", r, src_xmm));
                }
            }
            SlotLoc::Stack(spill_idx) => {
                let off = self.stack_slot_offset(spill_idx);
                self.ins(&format!("movsd qword ptr [rbp {}], {}", off, src_xmm));
            }
            SlotLoc::Unused => {}
        }
    }

    pub(super) fn emit_load_imm(&mut self, reg: &str, val: i64) {
        if val == 0 {
            self.ins(&format!("xor {}, {}", reg, reg));
        } else if (i32::MIN as i64..=i32::MAX as i64).contains(&val) {
            self.ins(&format!("mov {}, {}", reg, val));
        } else {
            self.ins(&format!("movabs {}, {}", reg, val));
        }
    }

    /// Loads f64 immediate into `xmm` using `r10` (never clobbers `rax`).
    pub(super) fn emit_load_flt_imm(&mut self, xmm: &str, val: f64) {
        let bits = val.to_bits();
        if bits == 0 {
            self.ins(&format!("xorpd {}, {}", xmm, xmm));
        } else {
            self.emit_load_imm("r10", bits as i64);
            self.ins(&format!("movq {}, r10", xmm));
        }
    }

    pub(super) fn emit_rbp_addr(&mut self, dst: &str, off: i64) {
        if off == 0 {
            self.ins(&format!("lea {}, [rbp]", dst));
        } else if off < 0 {
            self.ins(&format!("lea {}, [rbp - {}]", dst, -off));
        } else {
            self.ins(&format!("lea {}, [rbp + {}]", dst, off));
        }
    }

    pub(super) fn emit_struct_slot_addr(&mut self, slot: usize, dst: &str) {
        let rel = self
            .cur_struct_slot_rels
            .get(slot)
            .and_then(|r| *r)
            .unwrap_or(0);
        let off = self.cur_extra_base + rel as i64;
        self.emit_rbp_addr(dst, off);
    }

    pub(super) fn emit_expr_scratch_addr(&mut self, expr: &TExpr, dst: &str) {
        let key = expr as *const TExpr as usize;
        let rel = self
            .cur_expr_scratch
            .get(&key)
            .map(|(r, _)| *r)
            .unwrap_or(0);
        let off = self.cur_extra_base + rel as i64;
        self.emit_rbp_addr(dst, off);
    }

    pub(super) fn emit_hidden_ret_addr(&mut self, dst: &str) {
        let rel = self.cur_hidden_ret_rel.unwrap_or(0);
        let off = self.cur_extra_base + rel as i64;
        self.emit_rbp_addr(dst, off);
    }

    pub(super) fn emit_copy_bytes_with(&mut self, dst: &str, src: &str, size: usize, tmp: &str) {
        let mut off = 0usize;
        while off < size {
            let disp = if off == 0 {
                String::new()
            } else {
                format!(" + {}", off)
            };
            // An extern struct may end with less than a word.
            let (width, bytes) = match size - off {
                8.. => ("qword", 8),
                4.. => ("dword", 4),
                2.. => ("word", 2),
                _ => ("byte", 1),
            };
            let part = sized_reg(tmp, bytes);
            self.ins(&format!("mov {part}, {width} ptr [{src}{disp}]"));
            self.ins(&format!("mov {width} ptr [{dst}{disp}], {part}"));
            off += bytes;
        }
    }

    pub(super) fn resolve_int_atom(&mut self, expr: &TExpr, scratch: &str) -> Option<String> {
        match &expr.kind {
            TExprKind::LoadLocal(slot) => {
                if expr.ty.is_float() {
                    return None;
                }
                if expr.ty.is_value_aggregate(&self.layouts) {
                    self.emit_struct_slot_addr(*slot, scratch);
                    return Some(scratch.to_string());
                }
                if let Some(r) = self.cur_plan.reg_of(*slot) {
                    Some(r.to_string())
                } else {
                    self.emit_load_local_int(*slot, scratch);
                    Some(scratch.to_string())
                }
            }
            TExprKind::IntLit(v) => {
                self.emit_load_imm(scratch, *v);
                Some(scratch.to_string())
            }
            TExprKind::BoolLit(b) => {
                self.emit_load_imm(scratch, if *b { 1 } else { 0 });
                Some(scratch.to_string())
            }
            TExprKind::NullLit => {
                self.emit_load_imm(scratch, 0);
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

    pub(super) fn is_simple_int_expr(expr: &TExpr) -> bool {
        if Self::is_simple_int_atom(expr) {
            return true;
        }
        match &expr.kind {
            TExprKind::FieldLoad { base, field_ty, .. } => {
                is_word_field(field_ty) && Self::is_simple_int_atom(base)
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
                if !op_ok {
                    return false;
                }
                let rhs_ok = match op {
                    BinOp::Shl | BinOp::Shr | BinOp::UShr => matches!(rhs.kind, TExprKind::IntLit(v) if (0..64).contains(&v)),
                    _ => Self::is_simple_int_atom(rhs),
                };
                if !rhs_ok {
                    return false;
                }
                if Self::is_simple_int_atom(lhs) {
                    return true;
                }
                if let TExprKind::Binary {
                    op: inner_op,
                    lhs: il,
                    rhs: ir,
                    ..
                } = &lhs.kind
                {
                    return il.ty == Type::Int
                        && matches!(inner_op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl)
                        && Self::is_simple_int_atom(il)
                        && (if *inner_op == BinOp::Shl {
                            matches!(ir.kind, TExprKind::IntLit(v) if (0..64).contains(&v))
                        } else {
                            Self::is_simple_int_atom(ir)
                        });
                }
                false
            }
            _ => false,
        }
    }

    /// Evaluates a simple int expr into `dst` (or returns its own register if `LoadLocal` in a reg).
    /// Uses only `dst` and `tmp` (never clobbers `rax` unless `dst`/`tmp` is `rax`).
    pub(super) fn resolve_simple_int(
        &mut self,
        expr: &TExpr,
        dst: &str,
        tmp: &str,
    ) -> Option<String> {
        if let Some(r) = self.resolve_int_atom(expr, dst) {
            return Some(r);
        }
        match &expr.kind {
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty,
            } if is_word_field(field_ty) => {
                let breg = self.resolve_int_atom(base, dst)?;
                self.ins(&format!("mov {}, qword ptr [{} + {}]", dst, breg, offset));
                Some(dst.to_string())
            }
            TExprKind::SliceLen { slice } => {
                let sreg = self.resolve_int_atom(slice, dst)?;
                self.ins(&format!("mov {}, qword ptr [{} + 8]", dst, sreg));
                Some(dst.to_string())
            }
            TExprKind::SlicePtr { slice } => {
                let sreg = self.resolve_int_atom(slice, dst)?;
                self.ins(&format!("mov {}, qword ptr [{}]", dst, sreg));
                Some(dst.to_string())
            }
            TExprKind::Binary { op, lhs, rhs, .. } if lhs.ty == Type::Int => {
                let lreg = self.resolve_simple_int_lhs(lhs, dst, tmp)?;
                if lreg != dst {
                    self.ins(&format!("mov {}, {}", dst, lreg));
                }
                if let TExprKind::IntLit(imm) = rhs.kind {
                    if (i32::MIN as i64..=i32::MAX as i64).contains(&imm) {
                        match op {
                            BinOp::Add => { self.ins(&format!("add {}, {}", dst, imm)); return Some(dst.to_string()); }
                            BinOp::Sub => { self.ins(&format!("sub {}, {}", dst, imm)); return Some(dst.to_string()); }
                            BinOp::Mul => { self.ins(&format!("imul {}, {}, {}", dst, dst, imm)); return Some(dst.to_string()); }
                            BinOp::BitAnd => { self.ins(&format!("and {}, {}", dst, imm)); return Some(dst.to_string()); }
                            BinOp::BitOr => { self.ins(&format!("or {}, {}", dst, imm)); return Some(dst.to_string()); }
                            BinOp::BitXor => { self.ins(&format!("xor {}, {}", dst, imm)); return Some(dst.to_string()); }
                            BinOp::Shl if (0..64).contains(&imm) => { self.ins(&format!("shl {}, {}", dst, imm)); return Some(dst.to_string()); }
                            BinOp::Shr if (0..64).contains(&imm) => { self.ins(&format!("sar {}, {}", dst, imm)); return Some(dst.to_string()); }
                            BinOp::UShr if (0..64).contains(&imm) => { self.ins(&format!("shr {}, {}", dst, imm)); return Some(dst.to_string()); }
                            _ => {}
                        }
                    }
                }
                let rreg = self.resolve_int_atom(rhs, tmp)?;
                match op {
                    BinOp::Add => self.ins(&format!("add {}, {}", dst, rreg)),
                    BinOp::Sub => self.ins(&format!("sub {}, {}", dst, rreg)),
                    BinOp::Mul => self.ins(&format!("imul {}, {}", dst, rreg)),
                    BinOp::BitAnd => self.ins(&format!("and {}, {}", dst, rreg)),
                    BinOp::BitOr => self.ins(&format!("or {}, {}", dst, rreg)),
                    BinOp::BitXor => self.ins(&format!("xor {}, {}", dst, rreg)),
                    _ => return None,
                }
                Some(dst.to_string())
            }
            _ => None,
        }
    }

    fn resolve_simple_int_lhs(
        &mut self,
        expr: &TExpr,
        dst: &str,
        tmp: &str,
    ) -> Option<String> {
        if let Some(r) = self.resolve_int_atom(expr, dst) {
            return Some(r);
        }
        if let TExprKind::Binary { op, lhs, rhs, .. } = &expr.kind {
            if lhs.ty == Type::Int {
                let lreg = self.resolve_int_atom(lhs, dst)?;
                if lreg != dst {
                    self.ins(&format!("mov {}, {}", dst, lreg));
                }
                if let TExprKind::IntLit(imm) = rhs.kind {
                    if *op == BinOp::Shl && (0..64).contains(&imm) {
                        self.ins(&format!("shl {}, {}", dst, imm));
                        return Some(dst.to_string());
                    }
                    if (i32::MIN as i64..=i32::MAX as i64).contains(&imm) {
                        match op {
                            BinOp::Add => { self.ins(&format!("add {}, {}", dst, imm)); return Some(dst.to_string()); }
                            BinOp::Sub => { self.ins(&format!("sub {}, {}", dst, imm)); return Some(dst.to_string()); }
                            BinOp::Mul => { self.ins(&format!("imul {}, {}, {}", dst, dst, imm)); return Some(dst.to_string()); }
                            _ => {}
                        }
                    }
                }
                let rreg = self.resolve_int_atom(rhs, tmp)?;
                match op {
                    BinOp::Add => self.ins(&format!("add {}, {}", dst, rreg)),
                    BinOp::Sub => self.ins(&format!("sub {}, {}", dst, rreg)),
                    BinOp::Mul => self.ins(&format!("imul {}, {}", dst, rreg)),
                    _ => return None,
                }
                return Some(dst.to_string());
            }
        }
        None
    }

    pub(super) fn can_resolve_base_and_idx(&self, base: &TExpr, index: &TExpr) -> bool {
        let base_ok = match &base.kind {
            TExprKind::LoadLocal(_) => true,
            TExprKind::FieldLoad {
                base: inner,
                field_ty,
                ..
            } => is_word_field(field_ty) && matches!(inner.kind, TExprKind::LoadLocal(_)),
            _ => false,
        };
        base_ok && Self::is_simple_int_expr(index)
    }

    pub(super) fn resolve_simple_base(&mut self, base: &TExpr, scratch: &str) -> Option<String> {
        match &base.kind {
            TExprKind::LoadLocal(_) => self.resolve_int_atom(base, scratch),
            TExprKind::FieldLoad {
                base: inner,
                offset,
                field_ty,
            } if is_word_field(field_ty) => {
                let b = self.resolve_int_atom(inner, scratch)?;
                self.ins(&format!("mov {}, qword ptr [{} + {}]", scratch, b, offset));
                Some(scratch.to_string())
            }
            _ => None,
        }
    }

    pub(super) fn is_simple_flt_expr(&self, expr: &TExpr) -> bool {
        match &expr.kind {
            TExprKind::LoadLocal(_) | TExprKind::FloatLit(_) => true,
            TExprKind::FieldLoad {
                base,
                field_ty: Type::Float,
                ..
            } => Self::is_simple_int_atom(base),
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

    /// Resolves a simple float expr into `xmm_scratch` (or its own register). Uses only `xmm_scratch`, `rdx`, `rcx`, `r10`, `r11`.
    pub(super) fn resolve_simple_flt(&mut self, expr: &TExpr, xmm_scratch: &str) -> Option<String> {
        match &expr.kind {
            TExprKind::LoadLocal(slot) => {
                if let Some(r) = self.cur_plan.reg_of(*slot) {
                    Some(r.to_string())
                } else {
                    self.emit_load_local_flt(*slot, xmm_scratch);
                    Some(xmm_scratch.to_string())
                }
            }
            TExprKind::FloatLit(v) => {
                self.emit_load_flt_imm(xmm_scratch, *v);
                Some(xmm_scratch.to_string())
            }
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty: Type::Float,
            } => {
                let breg = self.resolve_int_atom(base, "r10")?;
                self.ins(&format!("movsd {}, qword ptr [{} + {}]", xmm_scratch, breg, offset));
                Some(xmm_scratch.to_string())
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
                let breg = self.resolve_simple_base(base, "rdx")?;
                let base_ptr = if *is_slice {
                    self.ins(&format!("mov rdx, qword ptr [{}]", breg));
                    "rdx".to_string()
                } else {
                    breg
                };
                if let TExprKind::IntLit(k) = index.kind {
                    if (0..=268_435_455).contains(&k) {
                        self.ins(&format!(
                            "movsd {}, qword ptr [{} + {}]",
                            xmm_scratch,
                            base_ptr,
                            k * 8
                        ));
                        return Some(xmm_scratch.to_string());
                    }
                }
                let ireg = self.resolve_simple_int(index, "rcx", "r10")?;
                self.ins(&format!(
                    "movsd {}, qword ptr [{} + {} * 8]",
                    xmm_scratch, base_ptr, ireg
                ));
                Some(xmm_scratch.to_string())
            }
            _ => None,
        }
    }

    /// Emits `call sym` wrapped in the mandatory 32-byte shadow space allocation.
    ///
    /// Microsoft x64 ABI invariant: before every `call`, `rsp` is 16-aligned and the
    /// caller has allocated 32 bytes of shadow space ("home space" for rcx/rdx/r8/r9)
    /// that the callee may freely clobber. All in-body stack traffic in this codegen
    /// uses multiples of 16 bytes, so `sub rsp, 32` preserves the alignment; any live
    /// temporaries pushed earlier stay ABOVE the freshly allocated shadow space, so the
    /// callee cannot clobber them.
    pub(super) fn emit_shadowed_call(&mut self, sym: &str) {
        self.ins("sub rsp, 32");
        self.ins(&format!("call {}", sym));
        self.ins("add rsp, 32");
    }

    /// Reserves the locals. Windows adds memory to a stack only when the page
    /// below its end is touched, so a large frame touches one page after the
    /// other. The arguments stay in their registers.
    pub(super) fn emit_frame(&mut self, bytes: usize) {
        const PAGE: usize = 4096;
        // Less than a page, as a call in the function pushes more.
        const SAFE: usize = PAGE / 2;
        if bytes > SAFE {
            let (next, last) = (self.next_label("page"), self.next_label("page_last"));
            self.ins(&format!("lea r11, [rsp - {bytes}]"));
            self.line(&format!("{next}:"));
            self.ins(&format!("lea r10, [rsp - {PAGE}]"));
            self.ins("cmp r10, r11");
            self.ins(&format!("jbe {last}"));
            self.ins("mov rsp, r10");
            self.ins("test qword ptr [rsp], rsp");
            self.ins(&format!("jmp {next}"));
            self.line(&format!("{last}:"));
            self.ins("mov rsp, r11");
            self.ins("test qword ptr [rsp], rsp");
        } else if bytes > 0 {
            self.ins(&format!("sub rsp, {bytes}"));
        }
    }

    pub(super) fn emit_print_cstr_literal(&mut self, text: &str) {
        self.uses_fmt_str = true;
        let lbl = self.intern_string(text);
        self.ins("lea rcx, [rip + .Lqed_fmt_str]");
        self.ins(&format!("lea rdx, [rip + {}]", lbl));
        self.emit_shadowed_call("printf");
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
                    self.ins(&format!("lea rcx, [rip + {label}]"));
                }
                None => self.ins("xor ecx, ecx"),
            }
            self.emit_shadowed_call("qed_thread_fail");
            return;
        }
        if let Some(text) = text {
            let label = self.intern_string(text);
            self.ins(&format!("lea rcx, [rip + {label}]"));
            self.emit_shadowed_call("qed_rt_fail");
            return;
        }
        self.ins("mov ecx, 1");
        self.emit_shadowed_call("exit");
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
