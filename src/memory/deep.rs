//! Types that lead back to themselves through other types, such as an
//! expression that holds an enum that holds an operator that holds two
//! expressions. Their destructors call each other. So that a deep structure
//! does not overflow the stack, they count how deep they are and put what lies
//! too deep on a list. The outermost call works the list off.
//!
//! Inside of such a group, a destructor takes the value, the depth and the list
//! so far, and returns the new list.

use std::collections::{HashMap, HashSet};

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::build::*;
use super::links::links;
use super::types::{DropKind, Types};

/// Destructors that may run inside of each other. A thread can have a stack of
/// 512 KB, and unoptimized frames are large.
const MAX_DEPTH: i64 = 200;

const DRAIN: &str = "_qed_drop_rest";

/// The slots with the depth and the list, in a destructor of such a group.
#[derive(Clone, Copy)]
pub(super) struct Chain {
    depth: usize,
    rest: usize,
}

#[derive(Default)]
pub(super) struct DeepTypes {
    known: HashMap<Type, bool>,
    /// Destructors that a list may name, by their number there.
    listed: Vec<(String, Type)>,
}

fn list() -> Type {
    Type::Pointer(Box::new(Type::Int))
}

fn inner_name(name: &str) -> String {
    format!("{name}_in")
}

impl DeepTypes {
    /// True if destructors of values inside of `ty` may reach `ty` again.
    pub fn contains(&mut self, types: &Types, ty: &Type) -> bool {
        if let Some(known) = self.known.get(ty) {
            return *known;
        }
        let mut seen = HashSet::new();
        let mut open = parts(types, ty);
        let mut found = false;
        while let Some(part) = open.pop() {
            if part == *ty {
                found = true;
                break;
            }
            if seen.insert(part.clone()) {
                open.extend(parts(types, &part));
            }
        }
        self.known.insert(ty.clone(), found);
        found
    }

    /// The parameters that follow the value.
    pub fn enter(&self, slots: &mut Slots) -> Chain {
        Chain { depth: slots.add("__qed_depth", Type::Int), rest: slots.add("__qed_rest", list()) }
    }

    /// Calls the destructor `name` of a type in a group.
    pub fn call(&self, name: &str, value: TExpr, chain: Option<Chain>) -> TStmt {
        let span = Span::dummy();
        let Some(chain) = chain else {
            return TStmt::Expr(call(name, vec![value], Type::Void, span));
        };
        let deeper = binary(BinOp::Add, local(chain.depth, Type::Int, span), int(1, span), Type::Int);
        let rest = local(chain.rest, list(), span);
        store(chain.rest, call(&inner_name(name), vec![value, deeper, rest], list(), span))
    }

    /// The destructor with this body, and the one that others call.
    pub fn functions(
        &mut self,
        name: &str,
        ty: &Type,
        chain: Chain,
        slots: Slots,
        mut body: Vec<TStmt>,
    ) -> [TFunction; 2] {
        let span = Span::dummy();
        let ret = |value| TStmt::Return { value: Some(value), span, runtime_ensures: Vec::new() };
        // A struct stored by value has no object to put on the list, but the
        // way back to it leads through one that has.
        if matches!(ty, Type::Pointer(_) | Type::Slice(_)) {
            let number = self.listed.len() as i64;
            self.listed.push((name.to_string(), ty.clone()));
            let note = TExpr {
                kind: TExprKind::NewStruct {
                    struct_key: String::new(),
                    size_bytes: 24,
                    field_inits: vec![
                        (0, ty.clone(), local(0, ty.clone(), span)),
                        (8, Type::Int, int(number, span)),
                        (16, list(), slots.load(chain.rest, span)),
                    ],
                    arena_slot: None,
                },
                ty: list(),
                span,
            };
            let too_deep = compare(BinOp::Gt, slots.load(chain.depth, span), int(MAX_DEPTH, span));
            let holds = not_null(slots.load(0, span));
            body.insert(0, when(too_deep, vec![when(holds, vec![ret(note)], None)], None));
        }
        body.push(ret(slots.load(chain.rest, span)));
        let inner = function(&inner_name(name), 3, list(), slots, body);

        let mut slots = Slots::default();
        let value = slots.add("object", ty.clone());
        let args = vec![slots.load(value, span), int(0, span), null(list(), span)];
        let rest = call(&inner_name(name), args, list(), span);
        let body = vec![TStmt::Expr(call(DRAIN, vec![rest], Type::Void, span))];
        [inner, function(name, 1, Type::Void, slots, body)]
    }

    /// The function that works a list off, if there may be one.
    pub fn drain(&self, zeroize: bool) -> Option<TFunction> {
        if self.known.values().all(|deep| !deep) {
            return None;
        }
        let span = Span::dummy();
        let mut slots = Slots::default();
        let rest = slots.add("rest", list());
        let note = slots.add("__qed_note", list());
        let tag = slots.add("__qed_tag", Type::Int);
        let load = |slots: &Slots, slot| slots.load(slot, span);
        let mut chain: Option<Vec<TStmt>> = None;
        let mut values = Vec::new();
        for (number, (name, ty)) in self.listed.iter().enumerate() {
            let value = slots.add("__qed_value", ty.clone());
            values.push(when(
                compare(BinOp::Eq, load(&slots, tag), int(number as i64, span)),
                vec![store(value, field(load(&slots, note), 0, ty.clone()))],
                None,
            ));
            let args = vec![load(&slots, value), int(0, span), load(&slots, rest)];
            let release = store(rest, call(&inner_name(name), args, list(), span));
            let active = compare(BinOp::Eq, load(&slots, tag), int(number as i64, span));
            chain = Some(vec![when(active, vec![release], chain.take())]);
        }
        let mut body = vec![
            store(note, load(&slots, rest)),
            store(tag, field(load(&slots, note), 8, Type::Int)),
            store(rest, field(load(&slots, note), 16, list())),
        ];
        body.extend(values);
        body.push(TStmt::DropPtr { slot: note, zero_bytes: zeroize.then_some(24) });
        body.extend(chain.unwrap_or_default());
        let body = vec![repeat(not_null(load(&slots, rest)), body)];
        Some(function(DRAIN, 1, Type::Void, slots, body))
    }
}

/// The types whose destructors the one of `ty` calls. The links of a list or a
/// tree are not among them: it follows these in a loop.
fn parts(types: &Types, ty: &Type) -> Vec<Type> {
    let has_drop = |ty: &Type| types.has_drop(ty);
    match types.drop_kind(ty) {
        None | Some(DropKind::Ptr { .. }) => Vec::new(),
        Some(DropKind::Slice { .. }) => ty.owned_elements(types.layouts).cloned().into_iter().collect(),
        Some(DropKind::DataEnum { key }) => {
            let payloads = types.layouts[&key].enum_variants.iter().filter_map(|(_, p)| p.clone());
            payloads.filter(has_drop).collect()
        }
        Some(DropKind::Inline { key }) => {
            types.layouts[&key].owned_fields.iter().map(|(_, ty)| ty.clone()).collect()
        }
        Some(DropKind::Struct { key, .. }) => {
            let layout = &types.layouts[&key];
            let (link, last, children) = links(types, &layout.owned_fields, ty);
            let mut out = Vec::new();
            for (at, part) in &layout.owned_fields {
                if types.is_buffer(ty, *at) {
                    continue;
                }
                if last != Some(*at) && !children.contains(at) {
                    out.push(part.clone());
                } else if link.as_ref().is_some_and(|link| !link.tags.is_empty()) {
                    // The loop follows the variants with a node in them. The
                    // others hold something else.
                    out.extend(parts(types, part).into_iter().filter(|part| part != ty));
                }
            }
            out.extend(layout.live_elems.iter().map(|(_, _, elem)| elem.clone()));
            out.extend(layout.map_drop.iter().flat_map(|map| [map.4.clone(), map.5.clone()]));
            out.retain(has_drop);
            out
        }
    }
}
