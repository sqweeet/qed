//! The two rules for back fields, see `mod.rs`, and what a store tells later
//! ones.

use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::super::state::Path;
use super::super::walk::{direct_local, path_of};
use super::super::writes::place;
use super::facts::{meet, Names, New, Value, Var, ANY};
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

    /// Any type that a pointer to a node can have.
    pub(super) fn may_lead_to_nodes(&self, ty: &Type) -> bool {
        self.holds_nodes(ty) || matches!(ty, Type::Pointer(_) | Type::Ptr)
    }

    pub(super) fn fail_field(&mut self, object: &Type, offset: usize) {
        match offset {
            ANY => self.fail_type(object),
            _ => _ = self.failed.fields.insert(place(object, offset)),
        }
    }

    /// A node that just left its place. Its pointers are not known.
    pub(super) fn taken(&self, ty: &Type) -> New {
        let fields = self.types.pointee(ty).into_iter().flat_map(|layout| &layout.fields);
        let plain = fields.filter(|(_, field, at)| self.is_node(field) && !self.types.owns_field(ty, *at));
        New { aims: plain.map(|(_, _, at)| (*at, Names::new())).collect(), pointed: true, ..New::default() }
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
        let Some((slot, new)) = value.slot.zip(to.new.as_ref()) else { return self.fail_field(&object.ty, offset) };
        let is_fine = |aim: &Names| meet(aim, &of.same) || meet(aim, &of.front);
        let wrong: Vec<usize> = new.aims.iter().filter(|(_, aim)| !is_fine(aim)).map(|(at, _)| *at).collect();
        if let Some(new) = &mut self.facts.vars[slot].new {
            new.wrong.extend(wrong);
        }
    }

    /// Is one of the names `a.f` with a back field `f` and `a` in `nodes`?
    fn behind_back(&self, names: &Names, nodes: &[&Names]) -> bool {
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
    fn rests_of(&self, value: &Var) -> Vec<Names> {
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
    pub(super) fn check_link(&mut self, object: &TExpr, value: &Value) {
        let at = self.facts.read(object, false, self.types);
        self.facts.too_late(at.slot);
        if value.var.null {
            return;
        }
        let is_right = self.is_right(&at.var.same, &value.var);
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
        let new = New { aims: Vec::new(), ..self.literal(whole) };
        for (offset, ty, value) in field_inits {
            if !self.is_node(ty) || self.types.owns_field(&whole.ty, *offset) {
                continue;
            }
            let value = self.value(value);
            // The nodes in it have no other name, unless they had one before.
            let used = field_inits.iter().filter_map(|(at, _, e)| direct_local(e).filter(|_| self.types.owns_field(&whole.ty, *at)));
            let is_inside = value.var.same.iter().any(|(root, _)| used.clone().any(|slot| slot == *root));
            if value.var.null {
                continue;
            }
            if is_inside || !new.rests.iter().all(|rest| meet(rest, &value.var.same)) {
                self.failed.fields.insert(place(&whole.ty, *offset));
            }
        }
    }

    pub(super) fn literal(&self, whole: &TExpr) -> New {
        let mut new = New::default();
        let TExprKind::NewStruct { field_inits, .. } = &whole.kind else { return new };
        for (offset, _, value) in field_inits.iter().filter(|(_, ty, _)| self.holds_nodes(ty) || self.holds_elements(ty)) {
            let value = self.value(value);
            if value.var.null {
                continue;
            }
            if self.is_node(&whole.ty) && !self.types.owns_field(&whole.ty, *offset) {
                new.aims.push((*offset, value.var.same));
                continue;
            }
            new.rests.extend(self.rests_of(&value.var));
        }
        new
    }

    /// The place has the value from now on.
    pub(super) fn note_store(&mut self, object: &TExpr, offset: usize, slot: Option<usize>) {
        let Some(slot) = slot else { return };
        let Some((root, mut fields)) = path_of(object) else { return };
        fields.push(place(&object.ty, offset));
        let path: Path = (root, fields);
        self.facts.vars[slot].same.insert(path);
    }
}
