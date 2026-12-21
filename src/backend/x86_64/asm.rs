use std::fmt::Write;

use super::Codegen;

pub(super) fn elf_sym(sym: &str) -> String {
    if sym.starts_with("Lfn_") {
        format!(".{}", sym)
    } else {
        sym.strip_prefix('_').unwrap_or(sym).to_string()
    }
}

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

    pub(super) fn slot_offset(slot: usize) -> i64 {
        -((slot as i64 + 1) * 8)
    }

    pub(super) fn emit_load_local_int(&mut self, slot: usize, dst_reg: &str) {
        let off = Self::slot_offset(slot);
        self.ins(&format!("mov {}, qword ptr [rbp {}]", dst_reg, off));
    }

    pub(super) fn emit_store_local_int(&mut self, slot: usize, src_reg: &str) {
        let off = Self::slot_offset(slot);
        self.ins(&format!("mov qword ptr [rbp {}], {}", off, src_reg));
    }

    pub(super) fn emit_load_local_flt(&mut self, slot: usize, dst_xmm: &str) {
        let off = Self::slot_offset(slot);
        self.ins(&format!("movsd {}, qword ptr [rbp {}]", dst_xmm, off));
    }

    pub(super) fn emit_store_local_flt(&mut self, slot: usize, src_xmm: &str) {
        let off = Self::slot_offset(slot);
        self.ins(&format!("movsd qword ptr [rbp {}], {}", off, src_xmm));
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

    pub(super) fn emit_print_cstr_literal(&mut self, text: &str) {
        self.uses_fmt_str = true;
        let lbl = self.intern_string(text);
        self.ins("lea rdi, [rip + .Lqed_fmt_str]");
        self.ins(&format!("lea rsi, [rip + {}]", lbl));
        self.ins("xor eax, eax");
        self.ins("call printf@PLT");
    }

    pub(super) fn emit_trap_with_message(&mut self, msg: &str) {
        let full = format!("RUNTIME CONTRACT VIOLATION: {}\n", msg);
        self.emit_print_cstr_literal(&full);
        self.ins("mov edi, 1");
        self.ins("call exit@PLT");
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
