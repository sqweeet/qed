//! The two rules for back fields, see `mod.rs`, and what a store tells later
//! ones.

use std::collections::HashSet;

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::super::state::Path;
use super::super::walk::{direct_local, each_expr, path_of};
use super::super::writes::place;
use super::aims::inner_aims;
use super::facts::{is_inside, meet, Names, New, Value, Var, ANY};
use super::pass::Pass;

impl Pass<'_> {
    pub(super) fn is_node(&self, ty: &Type) -> bool {
        matches!(ty, Type::Pointer(_)) && self.types.is_link(self.types.id(ty))
    }

    /// Does a value of this type own nodes?
    pub(super) fn holds_nodes(&self, ty: &Type) -> bool {
        self.is_node(ty) || {
            let parts = self.types.parts_of(self.types.id(ty));
            parts.iter().any(|part| self.is_node(&self.types.name(*part)))
        }
    }

    /// A node of this type may be in front of one that it points at.
    pub(super) fn fail_type(&mut self, ty: &Type) {
        let node = match ty {
            Type::Pointer(inner) => (**inner).clone(),
            other => other.clone(),
        };
        self.failed.types.insert(node);
    }

    /// The same for a buffer.
    pub(super) fn holds_elements(&self, ty: &Type) -> bool {
        matches!(ty, Type::Pointer(inner) if self.holds_nodes(inner))
    }

    pub(super) fn fail_field(&mut self, object: &Type, offset: usize) {
        match offset {
            ANY => self.fail_type(object),
            _ => _ = self.failed.fields.insert(place(object, offset)),
        }
    }

    /// The same for a store that is wrong by itself.
    fn fail_store(&mut self, object: &Type, offset: usize, span: Span) {
        let field = place(object, offset);
        if self.failed.fields.insert(field.clone()) {
            self.failed.stores.insert(field, (self.func.file.clone(), span.line));
        }
    }

    /// A node that just left its place. Its pointers are not known.
    pub(super) fn taken(&self, ty: &Type) -> New {
        let fields = self.types.pointee(ty).into_iter().flat_map(|layout| &layout.fields);
        let plain = fields.filter(|(_, field, at)| self.is_node(field) && !self.types.owns_field(ty, *at));
        New { aims: plain.map(|(_, _, at)| (*at, Names::new())).collect(), pointed: true, old: true, ..New::default() }
    }

    /// `object.offset = value` for a plain field of a node.
    pub(super) fn check_plain(&mut self, object: &TExpr, offset: usize, value: &Value) {
        if value.var.null {
            return;
        }
        let at = self.facts.read(object, false, self.types);
        let (of, to) = (&at.var, &value.var);
        // What a back field of a node in front leads to is not behind this one.
        if meet(&of.same, &to.same) || meet(&of.front, &to.same) || self.behind_back(&to.same, &[&of.same, &of.front]) {
            return;
        }
        let is_behind = |names: &Names| names.iter().any(|(root, _)| at.slot == Some(*root));
        // A new node leads nowhere yet, or only to what was behind the target.
        let is_new = of.new.as_ref().is_some_and(|new| {
            !new.pointed && !is_behind(&to.same) && !is_behind(&to.front) && new.rests.iter().all(|rest| meet(rest, &to.same))
        });
        if is_new {
            return;
        }
        // Nobody owns the target, so it is not behind any node.
        let Some((slot, new)) = value.slot.zip(to.new.as_ref()) else { return self.fail_store(&object.ty, offset, object.span) };
        let is_fine = |aim: &Names| meet(aim, &of.same) || meet(aim, &of.front);
        let wrong: Vec<usize> = new.aims.iter().filter(|(_, aim)| !is_fine(aim)).map(|(at, _)| *at).collect();
        if let Some(new) = &mut self.facts.vars[slot].new {
            new.wrong.extend(wrong);
        }
    }

    /// Is one of the names `a.f` with a back field `f` and `a` in `nodes`?
    pub(super) fn behind_back(&self, names: &Names, nodes: &[&Names]) -> bool {
        names.iter().any(|(slot, fields)| {
            let Some((last, front)) = fields.split_last() else { return false };
            let node = (*slot, front.to_vec());
            let pointer = Type::Pointer(Box::new(last.0.clone()));
            self.is_node(&pointer)
                && !self.types.owns_field(&pointer, last.1)
                && !self.failed.fields.contains(last)
                && nodes.iter().any(|names| names.contains(&node))
        })
    }

    /// For everything in the value that others may point at: the nodes that
    /// were in front of it.
    pub(super) fn rests_of(&self, value: &Var) -> Vec<Names> {
        let new = value.new.as_ref();
        let mut rests = new.map(|new| new.rests.clone()).unwrap_or_default();
        if new.is_none_or(|new| new.pointed) {
            rests.push(value.front.clone());
        }
        rests
    }

    /// Was all of this behind the node before?
    fn is_right(&self, at: &Names, value: &Var) -> bool {
        self.rests_of(value).iter().all(|front| meet(front, at) || self.behind_back(at, &[front]))
    }

    /// `object.link = value`: the nodes of `value` are behind `object` now.
    pub(super) fn check_link(&mut self, object: &TExpr, ty: &Type, value: &mut Value) {
        let at = self.facts.read(object, false, self.types);
        self.facts.too_late(at.slot);
        if value.var.null {
            return;
        }
        let is_right = self.is_right(&at.var.same, &value.var);
        self.settle_aims(object, &at, ty, value);
        let Some((slot, new)) = at.slot.zip(at.var.new.as_ref()) else {
            if !is_right {
                self.fail_type(&object.ty);
            }
            return;
        };
        // Nothing is in front of the node. Only its own pointers count.
        let rests = self.rests_of(&value.var);
        let is_fine = |aim: &Names| rests.iter().all(|rest| meet(rest, aim)) || aim.is_empty() && is_right;
        let wrong: Vec<usize> = new.aims.iter().filter(|(_, aim)| !is_fine(aim)).map(|(at, _)| *at).collect();
        if let Some(new) = &mut self.facts.vars[slot].new {
            new.wrong.extend(wrong);
            new.add_rests(rests);
        }
    }

    /// `buffer[i] = value`
    pub(super) fn check_element(&mut self, buffer: &TExpr, ty: &Type, value: &Value) {
        self.facts.too_late(None);
        if value.var.null {
            return;
        }
        let at = self.facts.read(buffer, false, self.types);
        let rests = self.rests_of(&value.var);
        if let Some(new) = at.slot.and_then(|slot| self.facts.vars[slot].new.as_mut()) {
            new.add_rests(rests);
        } else if !self.is_right(&(&at.var.same | &at.var.front), &value.var) {
            self.fail_type(ty);
        }
    }

    /// A new object, with the checks for its fields.
    pub(super) fn check_literal(&mut self, whole: &TExpr) {
        let TExprKind::NewStruct { field_inits, .. } = &whole.kind else { return };
        if !self.is_node(&whole.ty) {
            return;
        }
        let new = self.literal(whole);
        // The nodes in it have no other name, unless they had one before.
        let mut used = HashSet::new();
        for (_, _, value) in field_inits.iter().filter(|(at, ..)| self.types.owns_field(&whole.ty, *at)) {
            // In `move p.next` the node `p` stays where it is.
            let mut bases: HashSet<*const TExpr> = HashSet::new();
            each_expr(value, &mut |e| {
                if let TExprKind::FieldLoad { base, .. } = &e.kind {
                    bases.insert(&**base);
                }
                match e.kind {
                    TExprKind::Move { slot } => _ = used.insert(slot),
                    _ if bases.contains(&(e as *const TExpr)) => {}
                    _ => used.extend(direct_local(e)),
                }
            });
        }
        for (offset, ty, value) in field_inits {
            if !self.is_node(ty) || self.types.owns_field(&whole.ty, *offset) {
                continue;
            }
            let value = self.value(value);
            if value.var.null {
                continue;
            }
            let is_behind = value.var.same.iter().any(|path| used.contains(&path.0) && is_inside(path, self.types));
            if is_behind || !new.rests.iter().all(|rest| meet(rest, &value.var.same)) {
                self.fail_store(&whole.ty, *offset, whole.span);
            }
        }
        if !new.rests.is_empty() {
            self.fail_open(&whole.ty, &new.inner);
        }
    }

    pub(super) fn literal(&self, whole: &TExpr) -> New {
        let mut new = New::default();
        let TExprKind::NewStruct { field_inits, .. } = &whole.kind else { return new };
        for (offset, ty, value) in field_inits.iter().filter(|(_, ty, _)| self.holds_nodes(ty) || self.holds_elements(ty)) {
            let value = self.value(value);
            if value.var.null {
                continue;
            }
            if self.is_node(&whole.ty) && !self.types.owns_field(&whole.ty, *offset) {
                new.aims.push((*offset, value.var.same));
                continue;
            }
            new.rests.extend(self.rests_of(&value.var));
            new.inner.extend(value.var.new.iter().flat_map(|part| inner_aims(part, *ty == whole.ty)));
        }
        new
    }

    /// The parts of a new object are in it now.
    pub(super) fn use_literal(&mut self, whole: &TExpr) {
        let TExprKind::NewStruct { field_inits, .. } = &whole.kind else { return };
        let is_node = self.is_node(&whole.ty);
        let parts: Vec<_> = field_inits.iter().filter(|(_, ty, _)| self.may_lead_to_nodes(ty)).collect();
        for (offset, _, value) in parts {
            let value = self.value(value);
            let is_owned = self.types.owns_field(&whole.ty, *offset);
            if is_node && !is_owned {
                self.leave(&value);
            } else if is_owned && value.var.new.as_ref().is_some_and(|new| !new.old) {
                self.hand_over(&value);
            } else {
                self.use_up(&value);
            }
        }
    }

    /// The place has the value from now on.
    pub(super) fn note_store(&mut self, object: &TExpr, offset: usize, value: &Value) {
        let Some((root, mut fields)) = path_of(object) else { return };
        let changed = place(&object.ty, offset);
        // `c.at.at = n` changes `c.at` if that is `c` itself.
        let is_down = |(ty, at): &(Type, usize)| self.types.owns_field(&Type::Pointer(Box::new(ty.clone())), *at);
        if fields.contains(&changed) && !(is_down(&changed) && fields.iter().all(is_down)) {
            return;
        }
        fields.push(changed);
        let path: Path = (root, fields);
        match value.slot {
            Some(slot) => _ = self.facts.vars[slot].same.insert(path),
            None if self.is_node(&object.ty) => {}
            None => self.facts.equal.extend(value.var.same.iter().map(|same| (path.clone(), same.clone()))),
        }
    }
}
