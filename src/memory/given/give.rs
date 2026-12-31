//! An object without a known owner is freed or gets one.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::effects::Stored;
use super::fault::{describe, Fault};
use super::frame::{Given, State};
use super::names::Name;
use super::parts::{content, owned};
use super::value::{Dead, Key, Place, Ptr, Tag, Val};
use super::walk::Frame;
use super::address;

impl Frame<'_, '_> {
    /// The value of `expr` leaves for its new owner, or is freed.
    pub(super) fn give(&mut self, val: Val, expr: &TExpr, freed: bool) -> Result<Val, Fault> {
        let mut out = Val::default();
        let owned = owned(self.pass.types, &expr.ty);
        self.state.pending.push(val);
        let count = self.state.pending.last().map_or(0, |val| val.0.len());
        for index in 0..count {
            let (at, ptr) = self.state.pending.last().expect("just pushed").0[index].clone();
            self.state.pending.last_mut().expect("just pushed").0[index].1 = Ptr::default();
            // Of a struct only what it owns changes its owner.
            let ptr = match owned.iter().find(|(own, _)| *own == at) {
                Some((_, ty)) => self.give_one(ptr, ty, expr, freed)?,
                None => ptr,
            };
            out.add(at, &ptr);
        }
        self.state.pending.pop();
        Ok(out)
    }

    fn give_one(&mut self, ptr: Ptr, ty: &Type, expr: &TExpr, freed: bool) -> Result<Ptr, Fault> {
        if let Some(dead) = &ptr.dead {
            if dead.null || !self.state.live {
                return Ok(Ptr::default());
            }
            let what = describe(self.pass.types, self.code, expr);
            return Err(Fault { func: self.func, span: expr.span, what, dead: dead.clone(), again: Some(freed) });
        }
        if ptr.tags.is_empty() {
            return Ok(ptr);
        }
        Ok(self.end(ptr, ty, expr.span, freed))
    }

    /// The object is freed or belongs to somebody else from now on.
    fn end(&mut self, ptr: Ptr, ty: &Type, span: Span, freed: bool) -> Ptr {
        let (inside, fields) = content(self.pass.types, &self.state, &ptr, ty);
        let given = Given {
            key: ptr.key,
            tags: ptr.tags.clone(),
            content: inside,
            above: ptr.above.clone(),
            apart: ptr.apart.clone(),
            dead: Rc::new(Dead { span, func: self.func, freed, null: false }),
            sure: self.pass.lenient,
        };
        self.state.end_pointers(&given);
        if std::env::var("QDBG").is_ok() { eprintln!("QDBG end {:?} key {} places {:?}\n  guards {:?}\n  slots {:?}\n  pairs {:?}", span, ptr.key, ptr.places, self.state.guards, self.state.slots.iter().map(|(s, v)| (*s, v.ptrs().map(|p| (p.key, p.places.clone(), p.above.clone())).collect::<Vec<_>>())).collect::<Vec<_>>(), self.state.heap.pairs); }
        // What the object itself keeps stays good as long as the object does.
        let itself = |place: &&Place| !(!freed && ptr.key != 0 && place.key == ptr.key);
        let places: BTreeSet<Place> = ptr.places.iter().filter(itself).copied().collect();
        self.state.steps.note_give(ptr.key, places.iter(), &self.state.heap);
        self.state.end_fields(&given, &places, &fields);
        if freed {
            self.end_object(ptr.key);
        }
        let mut given = given;
        given.key = self.outer(given.key);
        given.above = self.outer_set(&given.above);
        given.apart = self.outer_set(&given.apart);
        self.effects.gives.insert(given);
        Ptr { places: BTreeSet::new(), ..ptr }
    }

    pub(super) fn end_object(&mut self, key: Key) {
        self.state.end_object(key);
        if self.outer(key) != 0 {
            self.state.gone.insert(key);
        }
    }

    /// `free(a.b)`: the field is null then.
    pub(super) fn empty_field(&mut self, target: &TExpr) {
        let mut target = target;
        while let TExprKind::Cast { expr, .. } = &target.kind {
            target = expr;
        }
        let TExprKind::FieldLoad { base, offset, .. } = &target.kind else { return };
        if base.ty.is_value_aggregate(self.pass.types.layouts) {
            return;
        }
        let Some(from) = self.last_base.clone().filter(|from| from.key != 0) else { return };
        for tag in &from.tags {
            if let Some(cell) = self.state.heap.cells.get_mut(&(*tag, *offset)) {
                if let Some(dead) = cell.stale.get_mut(&from.key) {
                    *dead = Rc::new(Dead { null: true, ..**dead });
                }
            }
        }
    }

    /// A name that the caller knows, or zero.
    pub(super) fn outer(&self, key: Key) -> Key {
        let names = &self.pass.names;
        if names.is_param(key, self.func) || !names.is_of(key, self.func) { key } else { 0 }
    }

    pub(super) fn outer_set(&self, keys: &BTreeSet<Key>) -> BTreeSet<Key> {
        keys.iter().copied().filter(|key| self.outer(*key) != 0).collect()
    }

    /// `base.offset = ptr`. `weak`: it is one element of many.
    pub(super) fn store(&mut self, base: &Ptr, offset: usize, ptr: &Ptr, weak: bool) {
        // A field that `free` left empty holds null.
        let ptr = match &ptr.dead {
            Some(dead) if dead.null => &Ptr { dead: ptr.dead.clone(), ..Ptr::default() },
            _ => ptr,
        };
        self.state.store(base, offset, ptr, weak);
        // Nobody else knows an object that is new here.
        let is_new = |tag: &Tag| matches!(tag, Tag::New { site, old: false } if self.effects.made.contains(site));
        if !base.tags.iter().all(is_new) {
            self.effects.changed.insert(offset);
        }
        if !ptr.tags.is_empty() {
            self.effects.stores.insert(Stored {
                base: base.tags.clone(),
                base_key: self.outer(base.key),
                offset,
                tags: ptr.tags.clone(),
                key: self.outer(ptr.key),
                above: self.outer_set(&ptr.above),
                apart: self.outer_set(&ptr.apart),
            });
        }
    }

    /// A new object. The one that this expression made before is an old one.
    pub(super) fn create(&mut self, expr: &TExpr, part: usize) -> Ptr {
        let site = self.pass.names.get(self.func, Name::Expr(address(expr), part));
        demote(&mut self.state, site);
        self.effects.made.insert(site);
        self.effects.age(site);
        self.state.forget(site);
        // It leads to nothing that is there already.
        let mut above = self.known();
        above.extend([Name::Before, Name::Outside].map(|name| self.pass.names.get(self.func, name)));
        let apart = above.clone();
        Ptr { key: site, tags: [Tag::New { site, old: false }].into(), above, apart, ..Ptr::default() }
    }

    /// The names of all objects that variables lead to.
    pub(super) fn known(&self) -> BTreeSet<Key> {
        self.state.ptrs().map(|ptr| ptr.key).filter(|key| *key != 0).collect()
    }
}

pub(super) fn demote(state: &mut State, site: u32) {
    state.retag(&|tag| tag.older(site));
}
