//! Heap and arena values: arrays, slices, structs and built strings.
use crate::sema::ir::TExpr;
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
        let header = self.object_storage(16, arena);
        self.line(&format!("Sl *{t} = {header};"));
        self.line(&format!("{t}->p = {data}; {t}->n = {len};"));
        Val { parts: Some((data, len)), ..Val::atom(t) }
    }

    fn object_storage(&self, size: usize, arena: Option<usize>) -> String {
        match arena {
            Some(s) => format!("qed_arena_alloc(&{}, {size})", self.slot_names[s]),
            None => format!("qed_calloc(1, {size})"),
        }
    }

    pub(super) fn array_lit(&mut self, elem_ty: &Type, elems: &[TExpr], arena: Option<usize>) -> Val {
        let stride = elem_ty.size_bytes_with(self.layouts);
        let data = self.array(&int_lit(elems.len().max(1) as i64), stride, arena);
        for (i, elem) in elems.iter().enumerate() {
            let v = self.expr(elem);
            let place = self.element(&data, &i.to_string(), elem_ty);
            self.line(&format!("{place} = {};", v.s));
        }
        self.slice(data, int_lit(elems.len() as i64), arena)
    }

    pub(super) fn new_struct(
        &mut self, ty: &Type, size: usize, inits: &[(usize, Type, TExpr)], arena: Option<usize>,
    ) -> Val {
        let t = self.temp();
        let base = if self.is_agg(ty) {
            let c = self.ctype(ty);
            self.line(&format!("{c} {t} = {{{{0}}}};"));
            format!("&{t}")
        } else {
            let storage = self.object_storage(size, arena);
            self.line(&format!("void *{t} = {storage};"));
            t.clone()
        };
        for (offset, field_ty, init) in inits {
            let v = self.expr(init);
            let place = self.field(&base, *offset, field_ty);
            self.line(&format!("{place} = {};", v.s));
        }
        Val::atom(t)
    }

    pub(super) fn str_build(&mut self, parts: &[TExpr], arena: Option<usize>) -> Val {
        let id = self.id();
        let k = parts.len();
        self.line(&format!("const char *s{id}[{k}]; i64 n{id}[{k}];"));
        for (i, part) in parts.iter().enumerate() {
            let v = self.expr(part);
            let fmt = match part.ty {
                Type::Str => {
                    self.line(&format!("s{id}[{i}] = {}; n{id}[{i}] = strlen(s{id}[{i}]);", v.s));
                    continue;
                }
                Type::Bool => {
                    let b = self.to_atom(v, &Type::Bool).s;
                    self.line(&format!("s{id}[{i}] = {b} ? \"true\" : \"false\"; n{id}[{i}] = {b} ? 4 : 5;"));
                    continue;
                }
                Type::Int | Type::U8 | Type::Enum(_, _) => format!("\"%lld\", (i64){}", v.s),
                Type::Float => format!("\"%.6g\", {}", v.s),
                _ => format!("\"%p\", (void *){}", v.s),
            };
            self.line(&format!("char b{id}_{i}[32]; s{id}[{i}] = b{id}_{i}; n{id}[{i}] = snprintf(b{id}_{i}, 32, {fmt});"));
        }
        let slot = arena.map_or("0".into(), |s| format!("&{}", self.slot_names[s]));
        self.line(&format!("void *t{id} = qed_join({slot}, {k}, s{id}, n{id});"));
        Val::atom(format!("t{id}"))
    }
}
