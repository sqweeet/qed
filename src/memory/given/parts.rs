//! Where the pointers in a value are, and what an object owns.

use std::collections::BTreeSet;

use crate::syntax::ast::Type;

use super::super::types::{struct_key, Types};
use super::frame::State;
use super::value::{Ptr, Tag};

/// The payload of an enum comes after its tag.
const PAYLOAD: usize = 8;

/// The pointers in a value of this type.
pub(super) fn pointers(types: &Types, ty: &Type) -> Vec<(usize, Type)> {
    let mut out = Vec::new();
    if types.tracks(ty) {
        collect(types, ty, 0, false, &mut out);
        out.sort_by_key(|(at, _)| *at);
        out.dedup_by_key(|(at, _)| *at);
    }
    out
}

/// Those of them that belong to it.
pub(super) fn owned(types: &Types, ty: &Type) -> Vec<(usize, Type)> {
    let mut out = Vec::new();
    collect(types, ty, 0, true, &mut out);
    out
}

fn collect(types: &Types, ty: &Type, at: usize, own: bool, out: &mut Vec<(usize, Type)>) {
    match ty {
        Type::Enum(..) => {
            for payload in types.payloads(ty).filter(|p| if own { types.has_drop(p) } else { types.tracks(p) }) {
                collect(types, payload, at + PAYLOAD, own, out);
            }
        }
        Type::Struct(..) => {
            let Some(layout) = struct_key(ty).and_then(|key| types.layouts.get(&key)) else { return };
            if own && !types.is_owner(ty) {
                return;
            }
            for (_, field, offset) in layout.fields.iter().filter(|(_, field, _)| types.tracks(field)) {
                let inline = matches!(field, Type::Enum(..)) || types.is_owner(field);
                if !own || inline || layout.owned_fields.iter().any(|(o, _)| o == offset) {
                    collect(types, field, at + offset, own, out);
                }
            }
        }
        _ => out.push((at, ty.clone())),
    }
}

/// The own fields of what a pointer leads to. The flag: the field leads to a
/// buffer that owns its elements.
fn own_fields(types: &Types, ty: &Type, elements: bool) -> Vec<(usize, Type, bool)> {
    let plain = |parts: Vec<(usize, Type)>| parts.into_iter().map(|(at, ty)| (at, ty, false)).collect::<Vec<_>>();
    match ty {
        Type::Slice(_) => ty.owned_elements(types.layouts).map(|elem| plain(owned(types, elem))).unwrap_or_default(),
        Type::Pointer(inner) if elements => plain(owned(types, inner)),
        Type::Pointer(inner) => {
            let Some(layout) = struct_key(inner).and_then(|key| types.layouts.get(&key)) else { return Vec::new() };
            let object = Type::clone(inner);
            let mut out = match types.is_owner(&object) {
                true => plain(owned(types, &object)),
                false => Vec::new(),
            };
            let buffer = |at: usize, elem: &Type| (at, Type::Pointer(Box::new(elem.clone())), true);
            out.extend(layout.live_elems.iter().map(|(data, _, elem)| buffer(*data, elem)));
            if let Some((keys, values, _, _, key, value)) = &layout.map_drop {
                out.extend([buffer(*keys, key), buffer(*values, value)]);
            }
            out
        }
        _ => Vec::new(),
    }
}

/// All objects that die with this one, and the fields that lead to them.
pub(super) fn content(
    types: &Types,
    state: &State,
    ptr: &Ptr,
    ty: &Type,
) -> (BTreeSet<Tag>, BTreeSet<(Tag, usize)>) {
    let (mut out, mut fields) = (BTreeSet::new(), BTreeSet::new());
    let mut seen: BTreeSet<(Tag, u32, bool)> = BTreeSet::new();
    let mut work: Vec<(Tag, Type, bool)> = ptr.tags.iter().map(|tag| (*tag, ty.clone(), false)).collect();
    // The first ones are the object itself, whose name says more.
    let mut first = work.len();
    while let Some((tag, ty, elements)) = work.pop() {
        let is_top = work.len() < first;
        first = first.min(work.len());
        if !is_top && !seen.insert((tag, types.id(&ty), elements)) {
            continue;
        }
        for (offset, field, buffer) in own_fields(types, &ty, elements) {
            if is_top && state.facts.is_empty(ptr.key, offset) {
                continue;
            }
            fields.insert((tag, offset));
            for target in state.heap.targets(tag, offset, types.id(&field)) {
                out.insert(target);
                work.push((target, field.clone(), buffer));
            }
        }
    }
    (out, fields)
}
