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
        self.ins(&format!("mov edx, {}", to as u8));
        self.ins(&format!("call {PRINT}@PLT"));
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
            Some(slot) => self.emit_local_addr(slot, "rdx"),
            None => self.ins("xor edx, edx"),
        }
        self.ins(&format!("call {FORMAT}@PLT"));
        self.release_values(size);
    }

    /// Evaluates the values into an array on the stack and passes it together
    /// with the template. Returns the size of the array.
    fn emit_template(&mut self, template: &Template, slot_types: &[Type]) -> usize {
        let size = (template.values.len() * 8).next_multiple_of(16);
        if size > 0 {
            self.ins(&format!("sub rsp, {}", size));
        }
        for (i, value) in template.values.iter().enumerate() {
            self.emit_expr(value, slot_types);
            let (mov, reg) = if value.ty.is_float() { ("movsd", "xmm0") } else { ("mov", "rax") };
            self.ins(&format!("{} qword ptr [rsp + {}], {}", mov, i * 8, reg));
        }
        let text = self.intern_string(&template.text);
        self.ins(&format!("lea rdi, [rip + {}]", text));
        self.ins("mov rsi, rsp");
        size
    }

    fn release_values(&mut self, size: usize) {
        if size > 0 {
            self.ins(&format!("add rsp, {}", size));
        }
    }
}
