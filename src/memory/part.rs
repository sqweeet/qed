//! Parts of objects: borrows that stay inside one part, and what they turn into
//! when an object is taken apart.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::syntax::ast::Type;

use super::release::Loss;
use super::types::{TyId, Types};
use super::value::{may_match, Loan, Reach, BEYOND};

/// An object borrowed from itself before it became a part of the holder. The
/// borrow goes where that part goes, and removing other parts does not end it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Within {
    /// Type of the part. The rest is what the part itself knew: the field that
    /// holds the borrow and the loan, whose root is the part.
    pub ty: TyId,
    pub offset: Option<usize>,
    pub loan: Loan,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Harm {
    None,
    /// The borrow moved away together with the memory it points to.
    Along,
    /// The borrow and its memory may be in different places now, or one of
    /// them is gone.
    Broken,
}

impl Types<'_> {
    /// Node types whose plain pointers are trusted when `field` of an object of
    /// type `holder` releases something. The nodes of a list or a tree point at
    /// each other, and its owner may keep a pointer to the last one. Which node
    /// was released is not known, so the programmer keeps these pointers right.
    pub fn trusted_nodes(&self, holder: &Type, field: Option<usize>) -> Vec<TyId> {
        let layout = self.pointee(holder);
        let fields = layout.iter().flat_map(|l| &l.owned_fields);
        let led_by = fields.filter(|(at, _)| field.is_none_or(|f| f == *at)).map(|(_, ty)| ty);
        std::iter::once(holder).chain(led_by).map(|ty| self.id(ty)).filter(|id| self.is_link(*id)).collect()
    }

    /// True if a plain field of the object, or of a part that it owns, may point
    /// to such a part. Releasing some of them can leave it behind in the others.
    pub fn points_inside(&self, object: &Type) -> bool {
        let parts = self.released_with(object);
        parts.iter().any(|part| {
            let Some(layout) = self.pointee(&self.name(*part)) else { return false };
            let is_plain = |at: usize| !layout.owned_fields.iter().any(|(own, _)| *own == at);
            let plain = layout.fields.iter().filter(|(_, _, at)| is_plain(*at)).map(|(_, field, _)| field);
            plain.filter(|field| self.tracks(field)).any(|field| {
                self.pointers_in(self.id(field)).iter().any(|ty| parts.binary_search(ty).is_ok())
            })
        })
    }

    /// `released_with` by id.
    pub fn parts_of(&self, ty: TyId) -> Rc<Vec<TyId>> {
        let name: Type = self.name(ty);
        self.released_with(&name)
    }

    /// True if a value of type `outer` is or may own one of type `inner`.
    pub fn has_part(&self, outer: TyId, inner: TyId) -> bool {
        self.parts_of(outer).binary_search(&inner).is_ok()
    }

    /// What a loss does to a borrow inside a part. `is_top` says that the part
    /// is the whole object of the root.
    pub fn harm(&self, within: &Within, is_top: bool, (loss, fresh): (&Loss, &BTreeSet<usize>)) -> Harm {
        if loss.owner == within.ty && within.offset.is_some_and(|at| fresh.contains(&at)) {
            return Harm::None;
        }
        let concerned = match loss.outer {
            true => is_top || loss.owner == within.ty,
            false => self.has_part(within.ty, loss.owner),
        };
        if !concerned {
            return Harm::None;
        }
        let Within { offset, loan, .. } = *within;
        let is_link = self.is_link(loan.ty);
        let is_node = loss.chain && is_link;
        if is_link && offset == Some(BEYOND) {
            // The place is behind a plain pointer, most likely in the same chain.
            return Harm::None;
        }
        if self.moves_place(within, loss) {
            let same = offset.is_some() && offset == loan.field;
            let whole = loss.field == offset && !self.is_led_to(within.ty, offset, loss.owner);
            // `n.next.prev = n`: the part is a node of this chain itself.
            let up = loan.reach == Reach::Whole && self.has_part(loss.part, within.ty);
            let in_chain = same || up || offset.is_none() && may_match(loan.field, loss.field);
            return if same && whole || is_node && in_chain { Harm::Along } else { Harm::Broken };
        }
        let lost = self.parts_of(loss.part);
        let hit = |ty: TyId| lost.binary_search(&ty).is_ok();
        let is_lost = match loan.reach {
            Reach::Whole => false,
            Reach::Cells => hit(loan.ty) || self.element(loan.ty).is_some_and(hit),
            _ => hit(loan.ty),
        };
        if is_lost && !is_node && self.concerns(within.ty, loan.field, loss) { Harm::Broken } else { Harm::None }
    }

    /// Did the field that holds the borrow move away with the lost value?
    pub fn moves_place(&self, within: &Within, loss: &Loss) -> bool {
        let part = self.name(within.ty);
        let is_inside = within.offset.is_none_or(|at| self.owns_field(&part, at));
        loss.moved && is_inside && self.name(loss.part) != Type::Str && self.concerns(within.ty, within.offset, loss)
    }

    /// True if a value moved away that may have the borrow, but surely not the
    /// memory it points to. Others like it in the part still borrow that.
    pub fn leaves_target(&self, within: &Within, loss: &Loss) -> bool {
        let target = match within.loan.reach {
            Reach::Whole => within.ty,
            _ => within.loan.ty,
        };
        let is_moved = |ty: TyId| self.has_part(loss.part, ty);
        let has_target = is_moved(target) || self.element(target).is_some_and(is_moved);
        self.moves_place(within, loss) && !has_target
    }

    /// May the lost value be what `field` of the part leads to? Either the part
    /// lost it, or an object behind that field did.
    fn concerns(&self, part: TyId, field: Option<usize>, loss: &Loss) -> bool {
        let is_own = loss.owner == part || loss.outer;
        field.is_none() || is_own && may_match(field, loss.field) || self.is_led_to(part, field, loss.owner)
    }

    /// Type of an `own` field, which is a buffer for the fields of `Vec`.
    pub fn field_type(&self, object: &Type, field: Option<usize>) -> Option<TyId> {
        let mut fields = self.pointee(object)?.owned_fields.iter();
        fields.find(|(at, _)| Some(*at) == field).map(|(_, ty)| self.id(ty))
    }

    fn is_led_to(&self, part: TyId, field: Option<usize>, owner: TyId) -> bool {
        self.field_type(&self.name(part), field).is_some_and(|ty| self.has_part(ty, owner))
    }
}
