//! print, println and string building through the C runtime.
use crate::backend::format::{Template, FORMAT, PRINT};
use crate::sema::ir::{Stream, TExpr};
use crate::syntax::ast::{FmtSpec, Type};

use super::Codegen;

impl Codegen {
    pub(super) fn emit_print(&mut self, newline: bool, to: Stream, args: &[TExpr], slot_types: &[Type]) {
        let layouts = std::mem::take(&mut self.layouts);
        let template = Template::print(args, newline, &layouts);
        self.layouts = layouts;
        if let (Some(text), Stream::Out) = (template.literal(), to) {
            self.emit_print_cstr_literal(&text);
            return;
        }
        let size = self.emit_template(&template, slot_types);
        self.ins(&format!("mov x2, #{}", to as u8));
        self.ins(&format!("bl _{PRINT}"));
        self.release_values(size);
    }

    pub(super) fn emit_str_build(
        &mut self,
        parts: &[TExpr],
        specs: &[FmtSpec],
        arena_slot: Option<usize>,
        slot_types: &[Type],
    ) {
        let layouts = std::mem::take(&mut self.layouts);
        let template = Template::string(parts, specs, &layouts);
        self.layouts = layouts;
        let size = self.emit_template(&template, slot_types);
        match arena_slot {
            Some(slot) => self.emit_local_addr(slot, "x2"),
            None => self.ins("mov x2, #0"),
        }
        self.ins(&format!("bl _{FORMAT}"));
        self.release_values(size);
    }

    /// Evaluates the values into an array on the stack and passes it together
    /// with the template. Returns the size of the array.
    fn emit_template(&mut self, template: &Template, slot_types: &[Type]) -> usize {
        let size = (template.values.len() * 8).next_multiple_of(16);
        if size > 4095 {
            self.emit_load_imm("x9", size as i64);
            self.ins("sub sp, sp, x9");
        } else if size > 0 {
            self.ins(&format!("sub sp, sp, #{}", size));
        }
        for (i, value) in template.values.iter().enumerate() {
            self.emit_expr(value, slot_types);
            let reg = if value.ty.is_float() { "d0" } else { "x0" };
            if i * 8 <= 32760 {
                self.ins(&format!("str {}, [sp, #{}]", reg, i * 8));
            } else {
                self.emit_load_imm("x9", (i * 8) as i64);
                self.ins(&format!("str {}, [sp, x9]", reg));
            }
        }
        let text = self.intern_string(&template.text);
        self.ins(&format!("adrp x0, {}@PAGE", text));
        self.ins(&format!("add x0, x0, {}@PAGEOFF", text));
        self.ins("mov x1, sp");
        size
    }

    fn release_values(&mut self, size: usize) {
        if size > 4095 {
            self.emit_load_imm("x9", size as i64);
            self.ins("add sp, sp, x9");
        } else if size > 0 {
            self.ins(&format!("add sp, sp, #{}", size));
        }
    }
}
