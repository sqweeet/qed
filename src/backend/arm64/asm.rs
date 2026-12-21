use std::fmt::Write;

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
        let full = format!("RUNTIME CONTRACT VIOLATION: {}\n", msg);
        self.emit_print_cstr_literal(&full);
        self.ins("mov x0, #1");
        self.ins("bl _exit");
    }

    pub(super) fn slot_offset(slot: usize) -> i64 {
        -((slot as i64 + 1) * 8)
    }

    pub(super) fn emit_load_local(&mut self, slot: usize, dst_reg: &str) {
        let off = Self::slot_offset(slot);
        if (-256..=255).contains(&off) {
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

    pub(super) fn emit_store_local(&mut self, slot: usize, src_reg: &str) {
        let off = Self::slot_offset(slot);
        if (-256..=255).contains(&off) {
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
