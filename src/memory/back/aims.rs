//! Where the plain pointers of new nodes lead when these get their place. In a
//! list, whatever is not behind a node is in front of it. A node with several
//! links has siblings too, and a pointer to one of them is not a back pointer:
//! the sibling may be freed while the node stays.

use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::facts::{meet, Names, New, Value, ANY};
use super::pass::Pass;

/// The pointers of a node that is behind another one now. Fields are known only
/// if both are of the same type.
pub(super) fn inner_aims(new: &New, is_same: bool) -> Vec<(usize, Names)> {
    let all = new.aims.iter().chain(&new.inner).filter(|_| !new.old);
    all.map(|(at, names)| (if is_same { *at } else { ANY }, names.clone())).collect()
}

impl Pass<'_> {
    /// May a node of this type have two others behind it that are not behind
    /// each other? The elements of a `Vec` are not followed, see `GUIDE.md`.
    fn has_branches(&self, ty: &Type) -> bool {
        let parts = self.types.parts_of(self.types.id(ty));
        parts.iter().any(|part| {
            let part = self.types.name(*part);
            let owned = self.types.pointee(&part).into_iter().flat_map(|layout| &layout.owned_fields);
            self.is_node(&part) && owned.filter(|(_, field)| self.is_node(field)).count() > 1
        })
    }

    /// These fields lead to a node that is not in front of their own one.
    pub(super) fn fail_open(&mut self, ty: &Type, open: &[(usize, Names)]) {
        if self.has_branches(ty) {
            open.iter().for_each(|(at, _)| self.fail_field(ty, *at));
        }
    }

    /// The new nodes of `value` are behind the node at `at` now.
    pub(super) fn settle_aims(&mut self, object: &TExpr, at: &Value, ty: &Type, value: &mut Value) {
        let Some(new) = value.var.new.as_mut().filter(|new| !new.old) else { return };
        let mut open = inner_aims(new, *ty == object.ty);
        new.aims.clear();
        new.inner.clear();
        if let Some(new) = value.slot.and_then(|slot| self.facts.vars[slot].new.as_mut()) {
            new.aims.clear();
            new.inner.clear();
        }
        open.retain(|(_, names)| !meet(names, &at.var.same) && !meet(names, &at.var.front) && !self.behind_back(names, &[&at.var.same, &at.var.front]));
        let rests = self.rests_of(&value.var);
        let (is_new, had_rests, had_open) = match &at.var.new {
            Some(new) if at.slot.is_some() && !new.old => (true, !new.rests.is_empty(), new.inner.clone()),
            _ => (false, false, Vec::new()),
        };
        // They may point at something that is in the same node by now.
        if !is_new || had_rests || !rests.is_empty() {
            self.fail_open(&object.ty, &open);
        }
        if !rests.is_empty() {
            self.fail_open(&object.ty, &had_open);
        }
        match at.slot.and_then(|slot| self.facts.vars[slot].new.as_mut()).filter(|_| is_new) {
            Some(new) => new.inner.extend(open),
            None => open.iter().for_each(|(_, names)| self.facts.point(names)),
        }
    }
}
