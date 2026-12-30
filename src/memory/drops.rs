//! Destructors. Every struct that owns something gets one shared drop
//! function, so its size does not depend on how deep the type nests.

use std::collections::HashMap;

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::build::*;
use super::deep::{Chain, DeepTypes};
use super::links::{links, Link};
use super::types::{DropKind, Types};

pub(super) struct DropGlue {
    zeroize: bool,
    names: HashMap<String, String>,
    functions: Vec<TFunction>,
    copies_strings: bool,
    deep: DeepTypes,
    /// Set while the body of a destructor of a deep type is built.
    chain: Option<Chain>,
}

impl DropGlue {
    pub fn new(zeroize: bool) -> Self {
        Self {
            zeroize,
            names: HashMap::new(),
            functions: Vec::new(),
            copies_strings: false,
            deep: DeepTypes::default(),
            chain: None,
        }
    }

    pub fn finish(mut self) -> Vec<TFunction> {
        self.functions.extend(self.deep.drain(self.zeroize));
        self.functions
    }

    /// Calls the destructor `name` with the value in `slot`.
    fn release(&mut self, types: &Types, slots: &Slots, slot: usize, name: &str) -> Vec<TStmt> {
        let chain = self.chain.filter(|_| self.deep.contains(types, &slots.types[slot]));
        vec![self.deep.call(name, slots.load(slot, Span::dummy()), chain)]
    }

    /// Builds the destructor `name` for the type `ty`.
    fn define(
        &mut self,
        types: &Types,
        name: &str,
        ty: &Type,
        body: impl FnOnce(&mut Self, &mut Slots, usize) -> Vec<TStmt>,
    ) {
        let mut slots = Slots::default();
        let object = slots.add("object", ty.clone());
        let chain = self.deep.contains(types, ty).then(|| self.deep.enter(&mut slots));
        let outer = std::mem::replace(&mut self.chain, chain);
        let body = body(self, &mut slots, object);
        self.chain = outer;
        match chain {
            Some(chain) => self.functions.extend(self.deep.functions(name, ty, chain, slots, body)),
            None => self.functions.push(function(name, 1, Type::Void, slots, body)),
        }
    }

    /// Statements that release the value in `slot`. Null is allowed. The slot
    /// must not be read afterwards.
    pub fn drop_slot(&mut self, types: &Types, slots: &mut Slots, slot: usize) -> Vec<TStmt> {
        let ty = slots.types[slot].clone();
        match types.drop_kind(&ty) {
            None => Vec::new(),
            Some(DropKind::Ptr { zero_bytes }) => vec![self.free(slot, zero_bytes)],
            Some(DropKind::Slice { .. }) if ty.owned_elements(types.layouts).is_some() => {
                let name = self.elements_function(types, &ty);
                self.release(types, slots, slot, &name)
            }
            Some(DropKind::Slice { elem_size }) => {
                vec![TStmt::DropSlice { slot, elem_size, zeroize: self.zeroize }]
            }
            Some(DropKind::DataEnum { key }) => self.drop_payload(types, slots, slot, &key, false),
            Some(DropKind::Inline { key }) => {
                let name = self.parts_function(types, &key, &ty);
                self.release(types, slots, slot, &name)
            }
            Some(DropKind::Struct { key, size_bytes }) => {
                if !Self::owns_contents(types, &key) {
                    return vec![self.free(slot, Some(size_bytes))];
                }
                let name = self.function_for(types, &key, &ty);
                self.release(types, slots, slot, &name)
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

    /// A copy of an enum whose only memory are strings.
    pub fn copy_enum(&mut self, types: &Types, value: TExpr) -> TExpr {
        let (ty, span) = (value.ty.clone(), value.span);
        let known = format!("copy of {ty}");
        let name = match self.names.get(&known) {
            Some(name) => name.clone(),
            None => {
                let name = format!("_qed_copy_enum{}", self.names.len());
                self.names.insert(known, name.clone());
                self.copy_function(types, &name, &ty);
                name
            }
        };
        call(&name, vec![value], ty, span)
    }

    fn copy_function(&mut self, types: &Types, name: &str, ty: &Type) {
        let Type::Enum(key, _) = ty else { unreachable!("called for an enum") };
        let (layout, span) = (&types.layouts[key], Span::dummy());
        let ret = |value| TStmt::Return { value: Some(value), span, runtime_ensures: Vec::new() };
        let mut slots = Slots::default();
        let value = slots.add("value", ty.clone());
        let value = slots.load(value, span);
        let mut body = Vec::new();
        for (tag, payload) in &layout.enum_variants {
            let Some(payload) = payload.as_ref().filter(|p| types.has_drop(p)) else { continue };
            let part = field(value.clone(), 8, payload.clone());
            let copy = match payload {
                Type::Str => self.copy_string(part),
                _ => self.copy_enum(types, part),
            };
            let kind = TExprKind::NewStruct {
                struct_key: key.clone(),
                size_bytes: layout.size_bytes,
                field_inits: vec![(0, Type::Int, int(*tag, span)), (8, payload.clone(), copy)],
                arena_slot: None,
            };
            let active = compare(BinOp::Eq, field(value.clone(), 0, Type::Int), int(*tag, span));
            body.push(when(active, vec![ret(TExpr { kind, ty: ty.clone(), span })], None));
        }
        body.push(ret(value));
        self.functions.push(function(name, 1, ty.clone(), slots, body));
    }

    fn free(&self, slot: usize, bytes: Option<usize>) -> TStmt {
        TStmt::DropPtr { slot, zero_bytes: bytes.filter(|_| self.zeroize) }
    }

    /// Frees the elements of a slice that owns them, and the slice itself.
    fn elements_function(&mut self, types: &Types, ty: &Type) -> String {
        let elem = ty.owned_elements(types.layouts).expect("a slice that owns its elements");
        let key = ty.to_string();
        if let Some(known) = self.names.get(&key) {
            return known.clone();
        }
        let name = match elem {
            Type::Str => "_qed_drop_strings".to_string(),
            _ => format!("_qed_drop_rows{}", self.names.len()),
        };
        self.names.insert(key, name.clone());
        let span = Span::dummy();
        self.define(types, &name, ty, |glue, slots, slice| {
            let index = slots.add("__qed_index", Type::Int);
            let item = slots.add("__qed_item", elem.clone());
            let (all, at) = (slots.load(slice, span), slots.load(index, span));
            let mut body = vec![store(item, slice_element(all.clone(), at.clone(), elem))];
            body.extend(glue.drop_slot(types, slots, item));
            body.push(store(index, binary(BinOp::Add, at.clone(), int(1, span), Type::Int)));
            let elem_size = elem.size_bytes_with(types.layouts);
            vec![when(
                not_null(all.clone()),
                vec![
                    store(index, int(0, span)),
                    repeat(compare(BinOp::Lt, at, slice_len(all)), body),
                    TStmt::DropSlice { slot: slice, elem_size, zeroize: glue.zeroize },
                ],
                None,
            )]
        });
        name
    }

    fn owns_contents(types: &Types, key: &str) -> bool {
        let layout = &types.layouts[key];
        !layout.owned_fields.is_empty() || layout.live_elems.is_some() || layout.release.is_some()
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
            let payload = slots.add("__qed_payload", ty.clone());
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
        self.define(types, &name, ty, |glue, slots, object| glue.struct_body(types, slots, object, key));
        name
    }

    /// Frees what a struct stored by value owns.
    fn parts_function(&mut self, types: &Types, key: &str, ty: &Type) -> String {
        let known = format!("parts of {key}");
        if let Some(name) = self.names.get(&known) {
            return name.clone();
        }
        let name = format!("_qed_drop_parts{}", self.names.len());
        self.names.insert(known, name.clone());
        let owned: Vec<_> = types.layouts[key].owned_fields.iter().collect();
        self.define(types, &name, ty, |glue, slots, object| {
            let load = slots.load(object, Span::dummy());
            glue.drop_fields(types, slots, &load, &owned)
        });
        name
    }

    fn drop_fields(&mut self, types: &Types, slots: &mut Slots, object: &TExpr, fields: &[&(usize, Type)]) -> Vec<TStmt> {
        let mut out = Vec::new();
        for (offset, ty) in fields {
            let part = slots.add("__qed_field", ty.clone());
            out.push(store(part, field(object.clone(), *offset, ty.clone())));
            out.extend(match types.is_buffer(&object.ty, *offset) {
                true => vec![self.free(part, None)],
                false => self.drop_slot(types, slots, part),
            });
        }
        out
    }

    fn struct_body(&mut self, types: &Types, slots: &mut Slots, object: usize, key: &str) -> Vec<TStmt> {
        let layout = &types.layouts[key];
        let ty = slots.types[object].clone();
        let load = local(object, ty.clone(), Span::dummy());
        if let Some(offset) = layout.release {
            return vec![when(not_null(load.clone()), vec![release_handle(load, offset)], None)];
        }
        let (link, last, children) = links(types, &layout.owned_fields, &ty);
        let is_link = |at: &usize| last == Some(*at) || children.contains(at);

        let mut release = self.drop_elements(types, slots, object, key);
        let owned: Vec<_> = layout.owned_fields.iter().filter(|(at, _)| !is_link(at)).collect();
        release.extend(self.drop_fields(types, slots, &load, &owned));
        let (Some(link), Some(last)) = (link, last) else {
            release.push(self.free(object, Some(layout.size_bytes)));
            return vec![when(not_null(load), release, None)];
        };

        // Lists and trees are released in a loop, not by recursion: a list of a
        // million nodes would overflow the stack. A child in any other link is
        // rotated above its parent, so every node ends up on the `last` chain.
        let next = slots.add("__qed_next", ty.clone());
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
                let tag = slots.add("__qed_tag", Type::Int);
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
                let part = slots.add("__qed_leaf", link.ty.clone());
                out.push(store(part, field(object.clone(), *offset, link.ty.clone())));
                out.extend(self.drop_slot(types, slots, part));
            }
        }
        out.extend(link.find(object, last, next, &object.ty));
        if !link.tags.is_empty() {
            let part = slots.add("__qed_leaf", link.ty.clone());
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
        let count = member(slots, "__qed_count", count, Type::Int);
        let data = member(slots, "__qed_data", data, Type::Pointer(Box::new(elem.clone())));
        let states =
            states.map(|s| member(slots, "__qed_states", s, Type::Pointer(Box::new(Type::U8))));

        let index = slots.add("__qed_index", Type::Int);
        let at = local(index, Type::Int, span);
        let item = slots.add("__qed_item", elem.clone());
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

/// `object.release(object)`: a handle of `std/thread` or `std/tcp` ends itself.
fn release_handle(object: TExpr, offset: usize) -> TStmt {
    let span = Span::dummy();
    let ty = Type::Fn { params: vec![Type::Ptr], ret: Box::new(Type::Void) };
    let callee = Box::new(field(object.clone(), offset, ty));
    let from_ty = object.ty.clone();
    let raw = TExprKind::Cast { expr: Box::new(object), from_ty, to_ty: Type::Ptr };
    let args = vec![TExpr { kind: raw, ty: Type::Ptr, span }];
    TStmt::Expr(TExpr { kind: TExprKind::CallIndirect { callee, args }, ty: Type::Void, span })
}
