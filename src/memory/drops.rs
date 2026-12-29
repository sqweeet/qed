//! Destructors. Every struct that owns something gets one shared drop
//! function, so its size does not depend on how deep the type nests.

use std::collections::HashMap;

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::build::*;
use super::links::{links, Link};
use super::types::{DropKind, Types};

pub(super) struct DropGlue {
    zeroize: bool,
    names: HashMap<String, String>,
    pub functions: Vec<TFunction>,
    copies_strings: bool,
}

impl DropGlue {
    pub fn new(zeroize: bool) -> Self {
        Self { zeroize, names: HashMap::new(), functions: Vec::new(), copies_strings: false }
    }

    /// Statements that release the value in `slot`. Null is allowed. The slot
    /// must not be read afterwards.
    pub fn drop_slot(&mut self, types: &Types, slots: &mut Slots, slot: usize) -> Vec<TStmt> {
        let ty = slots.types[slot].clone();
        match types.drop_kind(&ty) {
            None => Vec::new(),
            Some(DropKind::Ptr { zero_bytes }) => vec![self.free(slot, zero_bytes)],
            Some(DropKind::Slice { .. }) if types.owns_elements(&ty) => {
                let name = self.strings_function();
                let value = slots.load(slot, Span::dummy());
                vec![TStmt::Expr(call(&name, vec![value], Type::Void, Span::dummy()))]
            }
            Some(DropKind::Slice { elem_size }) => {
                vec![TStmt::DropSlice { slot, elem_size, zeroize: self.zeroize }]
            }
            Some(DropKind::DataEnum { key }) => self.drop_payload(types, slots, slot, &key, false),
            Some(DropKind::Struct { key, size_bytes }) => {
                if !Self::owns_contents(types, &key) {
                    return vec![self.free(slot, Some(size_bytes))];
                }
                let name = self.function_for(types, &key, &ty);
                let value = slots.load(slot, Span::dummy());
                vec![TStmt::Expr(call(&name, vec![value], Type::Void, Span::dummy()))]
            }
        }
    }

    /// A heap copy of a string. The shared helper keeps null as null.
    pub fn copy_string(&mut self, value: TExpr) -> TExpr {
        const NAME: &str = "_qed_copy_str";
        let span = value.span;
        let build = |part: TExpr| TExpr {
            kind: TExprKind::StrBuild { parts: vec![part], specs: Vec::new(), arena_slot: None },
            ty: Type::Str,
            span,
        };
        if matches!(value.kind, TExprKind::StrLit(_) | TExprKind::EncryptedStr { .. }) {
            return build(value);
        }
        if !self.copies_strings {
            self.copies_strings = true;
            let mut slots = Slots::default();
            let text = slots.add("text", Type::Str);
            let text = slots.load(text, Span::dummy());
            let ret = |value| TStmt::Return { value: Some(value), span, runtime_ensures: Vec::new() };
            let body = vec![
                when(is_null(text.clone()), vec![ret(null(Type::Str, span))], None),
                ret(build(text)),
            ];
            self.functions.push(function(NAME, 1, Type::Str, slots, body));
        }
        call(NAME, vec![value], Type::Str, span)
    }

    fn free(&self, slot: usize, bytes: Option<usize>) -> TStmt {
        TStmt::DropPtr { slot, zero_bytes: bytes.filter(|_| self.zeroize) }
    }

    /// Frees the strings of a `str[]` and the slice itself.
    fn strings_function(&mut self) -> String {
        const NAME: &str = "_qed_drop_strings";
        if self.names.insert(NAME.to_string(), NAME.to_string()).is_some() {
            return NAME.to_string();
        }
        let span = Span::dummy();
        let mut slots = Slots::default();
        let ty = Type::Slice(Box::new(Type::Str));
        let slice = slots.add("slice", ty.clone());
        let index = slots.add("__index", Type::Int);
        let item = slots.add("__item", Type::Str);
        let (all, at) = (slots.load(slice, span), slots.load(index, span));
        let part = |kind, ty| TExpr { kind, ty, span };
        let len = part(TExprKind::SliceLen { slice: Box::new(all.clone()) }, Type::Int);
        let load = part(
            TExprKind::IndexLoad {
                base: Box::new(all.clone()),
                index: Box::new(at.clone()),
                elem_ty: Type::Str,
                is_slice: true,
                check_bounds: false,
            },
            Type::Str,
        );
        let body = vec![
            store(item, load),
            self.free(item, None),
            store(index, binary(BinOp::Add, at.clone(), int(1, span), Type::Int)),
        ];
        let body = vec![when(
            not_null(all),
            vec![
                store(index, int(0, span)),
                repeat(compare(BinOp::Lt, at, len), body),
                TStmt::DropSlice { slot: slice, elem_size: 8, zeroize: self.zeroize },
            ],
            None,
        )];
        self.functions.push(function(NAME, 1, Type::Void, slots, body));
        NAME.to_string()
    }

    fn owns_contents(types: &Types, key: &str) -> bool {
        let layout = &types.layouts[key];
        !layout.owned_fields.is_empty() || layout.live_elems.is_some()
    }

    /// Frees only a string payload: the other payloads are borrowed.
    pub fn drop_text(&mut self, types: &Types, slots: &mut Slots, slot: usize) -> Vec<TStmt> {
        match types.drop_kind(&slots.types[slot]) {
            Some(DropKind::DataEnum { key }) => self.drop_payload(types, slots, slot, &key, true),
            _ => Vec::new(),
        }
    }

    /// The active payload, selected by the tag. A moved-out enum has tag -1.
    fn drop_payload(
        &mut self,
        types: &Types,
        slots: &mut Slots,
        slot: usize,
        key: &str,
        only_text: bool,
    ) -> Vec<TStmt> {
        let mut chain: Option<Vec<TStmt>> = None;
        let variants = &types.layouts[key].enum_variants;
        for (tag, payload) in variants.iter().rev() {
            let Some(ty) = payload.as_ref().filter(|t| types.has_drop(t)) else { continue };
            let value = slots.load(slot, Span::dummy());
            let payload = slots.add("__payload", ty.clone());
            let mut body = vec![store(payload, field(value.clone(), 8, ty.clone()))];
            body.extend(if only_text && *ty != Type::Str {
                self.drop_text(types, slots, payload)
            } else {
                self.drop_slot(types, slots, payload)
            });
            if body.len() == 1 {
                continue;
            }
            let active = compare(BinOp::Eq, field(value, 0, Type::Int), int(*tag, Span::dummy()));
            chain = Some(vec![when(active, body, chain.take())]);
        }
        chain.unwrap_or_default()
    }

    fn function_for(&mut self, types: &Types, key: &str, ty: &Type) -> String {
        if let Some(name) = self.names.get(key) {
            return name.clone();
        }
        let name = format!("_qed_drop_{}", self.names.len());
        // Registered before the body is built: the type may contain itself.
        self.names.insert(key.to_string(), name.clone());
        let mut slots = Slots::default();
        let object = slots.add("object", ty.clone());
        let body = self.struct_body(types, &mut slots, object, key);
        self.functions.push(function(&name, 1, Type::Void, slots, body));
        name
    }

    fn struct_body(&mut self, types: &Types, slots: &mut Slots, object: usize, key: &str) -> Vec<TStmt> {
        let layout = &types.layouts[key];
        let ty = slots.types[object].clone();
        let load = local(object, ty.clone(), Span::dummy());
        let (link, last, children) = links(types, &layout.owned_fields, &ty);
        let is_link = |at: &usize| last == Some(*at) || children.contains(at);

        let mut release = self.drop_elements(types, slots, object, key);
        for (offset, field_ty) in layout.owned_fields.iter().filter(|(at, _)| !is_link(at)) {
            let part = slots.add("__field", field_ty.clone());
            release.push(store(part, field(load.clone(), *offset, field_ty.clone())));
            release.extend(self.drop_slot(types, slots, part));
        }
        let (Some(link), Some(last)) = (link, last) else {
            release.push(self.free(object, Some(layout.size_bytes)));
            return vec![when(not_null(load), release, None)];
        };

        // Lists and trees are released in a loop, not by recursion: a list of a
        // million nodes would overflow the stack. A child in any other link is
        // rotated above its parent, so every node ends up on the `last` chain.
        let next = slots.add("__next", ty.clone());
        let child = local(next, ty.clone(), Span::dummy());
        let mut first = self.drop_leaves(types, slots, &load, (&link, &children, last), next);
        first.append(&mut release);
        first.push(self.free(object, Some(layout.size_bytes)));
        first.push(store(object, child.clone()));
        let mut release = first;
        for offset in children.iter().rev() {
            let mut rotate = Vec::new();
            let below = field(child.clone(), last, link.ty.clone());
            if link.tags.is_empty() {
                rotate.push(store_field(load.clone(), *offset, below));
                rotate.push(store_field(child.clone(), last, load.clone()));
            } else {
                let tag = slots.add("__tag", Type::Int);
                rotate.push(store(tag, field(load.clone(), *offset, Type::Int)));
                rotate.push(store_field(load.clone(), *offset, below));
                rotate.push(store_field(child.clone(), last, slots.load(tag, Span::dummy())));
                rotate.push(store_field(child.clone(), last + 8, load.clone()));
            }
            rotate.push(store(object, child.clone()));
            let mut step = link.find(&load, *offset, next, &ty);
            step.push(when(not_null(child.clone()), rotate, Some(release)));
            release = step;
        }
        vec![repeat(not_null(load), release)]
    }

    /// Finds the next node of the chain. Enum links that lead to no node may
    /// hold something else, which is released here.
    fn drop_leaves(
        &mut self,
        types: &Types,
        slots: &mut Slots,
        object: &TExpr,
        (link, children, last): (&Link, &[usize], usize),
        next: usize,
    ) -> Vec<TStmt> {
        let mut out = Vec::new();
        if !link.tags.is_empty() {
            for offset in children {
                let part = slots.add("__leaf", link.ty.clone());
                out.push(store(part, field(object.clone(), *offset, link.ty.clone())));
                out.extend(self.drop_slot(types, slots, part));
            }
        }
        out.extend(link.find(object, last, next, &object.ty));
        if !link.tags.is_empty() {
            let part = slots.add("__leaf", link.ty.clone());
            let mut leaf = vec![store(part, field(object.clone(), last, link.ty.clone()))];
            leaf.extend(self.drop_slot(types, slots, part));
            out.push(when(is_null(slots.load(next, Span::dummy())), leaf, None));
        }
        out
    }

    /// Elements owned by a standard container: `0..len` of a `Vec`, the
    /// occupied cells of a `Map`.
    fn drop_elements(&mut self, types: &Types, slots: &mut Slots, object: usize, key: &str) -> Vec<TStmt> {
        let layout = &types.layouts[key];
        let mut out = Vec::new();
        if let Some((data, len, elem)) = &layout.live_elems {
            out.extend(self.drop_array(types, slots, object, *data, *len, elem, None));
        }
        if let Some((keys, vals, states, cap, key_ty, val_ty)) = &layout.map_drop {
            out.extend(self.drop_array(types, slots, object, *keys, *cap, key_ty, Some(*states)));
            out.extend(self.drop_array(types, slots, object, *vals, *cap, val_ty, Some(*states)));
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn drop_array(
        &mut self,
        types: &Types,
        slots: &mut Slots,
        object: usize,
        data: usize,
        count: usize,
        elem: &Type,
        states: Option<usize>,
    ) -> Vec<TStmt> {
        if !types.has_drop(elem) {
            return Vec::new();
        }
        let span = Span::dummy();
        let load = slots.load(object, span);
        let mut out = Vec::new();
        let mut member = |slots: &mut Slots, name: &str, offset: usize, ty: Type| {
            let slot = slots.add(name, ty.clone());
            out.push(store(slot, field(load.clone(), offset, ty)));
            slots.load(slot, span)
        };
        let count = member(slots, "__count", count, Type::Int);
        let data = member(slots, "__data", data, Type::Pointer(Box::new(elem.clone())));
        let states =
            states.map(|s| member(slots, "__states", s, Type::Pointer(Box::new(Type::U8))));

        let index = slots.add("__index", Type::Int);
        let at = local(index, Type::Int, span);
        let item = slots.add("__item", elem.clone());
        let mut body = vec![store(item, element(data, at.clone(), elem.clone()))];
        body.extend(self.drop_slot(types, slots, item));
        if let Some(states) = states {
            let mut one = int(1, span);
            one.ty = Type::U8;
            let occupied = compare(BinOp::Eq, element(states, at.clone(), Type::U8), one);
            body = vec![when(occupied, body, None)];
        }
        body.push(store(index, binary(BinOp::Add, at.clone(), int(1, span), Type::Int)));
        out.push(store(index, int(0, span)));
        out.push(repeat(compare(BinOp::Lt, at, count), body));
        out
    }
}
