//! Heap and arena values: arrays, slices, structs and built strings.
use std::collections::BTreeMap;

use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::expr::int_lit;
use super::value::Val;
use super::CGen;

impl CGen<'_> {
    pub(super) fn length(&mut self, len: &TExpr, check: bool) -> String {
        let v = self.expr(len);
        let n = self.to_atom(v, &Type::Int).s;
        if check {
            self.violation_unless(&format!("{n} >= 0"), "negative allocation length");
        }
        n
    }

    /// Zeroed storage for `n` elements.
    pub(super) fn array(&mut self, n: &str, stride: usize, arena: Option<usize>) -> String {
        let t = self.temp();
        let call = match arena {
            Some(s) => format!("qed_arena_array(&{}, {n}, {stride})", self.slot_names[s]),
            None => format!("qed_alloc({n}, {stride})"),
        };
        self.line(&format!("void *{t} = {call};"));
        t
    }

    pub(super) fn slice(&mut self, data: String, len: String, arena: Option<usize>) -> Val {
        let t = self.temp();
        let header = self.object_storage(16, true, arena);
        self.line(&format!("Sl *{t} = {header};"));
        self.line(&format!("{t}->p = {data}; {t}->n = {len};"));
        Val { parts: Some((data, len)), ..Val::atom(t) }
    }

    /// Memory for one object: zeroed unless every byte is about to be written.
    fn object_storage(&self, size: usize, filled: bool, arena: Option<usize>) -> String {
        match arena {
            None if filled => format!("qed_malloc({size})"),
            Some(s) => format!("qed_arena_alloc(&{}, {size})", self.slot_names[s]),
            None => format!("qed_calloc(1, {size})"),
        }
    }

    pub(super) fn array_lit(&mut self, elem_ty: &Type, elems: &[TExpr], arena: Option<usize>) -> Val {
        let stride = elem_ty.size_bytes_with(self.layouts);
        let data = self.array(&int_lit(elems.len().max(1) as i64), stride, arena);
        for (i, elem) in elems.iter().enumerate() {
            let v = self.expr(elem);
            let place = self.slice_element(&data, &i.to_string(), elem_ty);
            self.line(&format!("{place} = {};", v.s));
        }
        self.slice(data, int_lit(elems.len() as i64), arena)
    }

    pub(super) fn new_struct(
        &mut self, ty: &Type, size: usize, inits: &[(usize, Type, TExpr)], arena: Option<usize>,
    ) -> Val {
        let t = self.temp();
        if self.is_agg(ty) {
            let c = self.ctype(ty);
            if let Some(data) = self.constant(size, inits) {
                self.line(&format!("{c} {t}; memcpy(&{t}, {data}, {size});"));
                return Val::atom(t);
            }
            self.line(&format!("{c} {t} = {{{{0}}}};"));
            self.fields(&format!("&{t}"), 0, inits);
            return Val::atom(t);
        }
        let storage = self.object_storage(size, self.fills(ty, size, inits), arena);
        self.line(&format!("void *{t} = {storage};"));
        for (offset, field_ty, init) in inits {
            let v = self.expr(init);
            let place = self.field(&t, *offset, field_ty);
            self.line(&format!("{place} = {};", v.s));
        }
        Val::atom(t)
    }

    /// Fills a zeroed inline struct. A literal inside of it needs no copy.
    fn fields(&mut self, base: &str, start: usize, inits: &[(usize, Type, TExpr)]) {
        for (offset, field_ty, init) in inits {
            match &init.kind {
                TExprKind::NewStruct { field_inits, arena_slot: None, size_bytes, .. } if self.is_agg(&init.ty) => {
                    let start = start + offset;
                    match self.constant(*size_bytes, field_inits) {
                        Some(data) => self.line(&format!("memcpy((char *){base} + {start}, {data}, {size_bytes});")),
                        None => self.fields(base, start, field_inits),
                    }
                }
                _ => {
                    let v = self.expr(init);
                    self.stores += 1;
                    let place = self.field(base, start + offset, field_ty);
                    self.line(&format!("{place} = {};", v.s));
                }
            }
        }
    }

    /// Whether storing the fields writes every byte of an object. The rest of a
    /// word stays free behind a narrow number, and C may read the padding of
    /// an `extern struct`, so that memory has to be zero.
    fn fills(&self, ty: &Type, size: usize, inits: &[(usize, Type, TExpr)]) -> bool {
        let is_c = |ty: &Type| ty.struct_layout(self.layouts).is_some_and(|l| l.c_align.is_some());
        if is_c(ty) || inits.iter().any(|(_, ty, _)| self.is_agg(ty) && is_c(ty)) {
            return false;
        }
        let written: BTreeMap<usize, usize> = inits.iter().map(|(at, ty, _)| (*at, match ty {
            Type::U8 | Type::Bool => 8,
            _ => ty.size_bytes_with(self.layouts),
        })).collect();
        written.values().sum::<usize>() == size
    }
}
