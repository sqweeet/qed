//! Reading memory: what a loaded value owns and borrows.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::super::release::Release;
use super::super::spot::Fresh;
use super::super::types::{TyId, ANY, HIDDEN, UNKNOWN};
use super::super::value::{may_match, Held, Loan, Owns, Reach, Root, Val, BEYOND};
use super::{Analyzer, Res};

/// Pointers between the nodes of one linked structure, which count as right.
pub(super) struct Trusted {
    /// The holder of the structure.
    pub root: Root,
    pub nodes: Vec<TyId>,
    /// False if only the holder's own memory was released. A pointer to the
    /// holder itself is no pointer to some other node.
    pub any_node: bool,
}

impl Analyzer<'_> {
    pub(super) fn load_local(&mut self, slot: usize, expr: &TExpr) -> Result<Res, CompileError> {
        self.check_usable(slot, expr.span)?;
        if !self.ctx.types.tracks(&expr.ty) {
            return Ok(Res { expr: expr.clone(), val: Val::none() });
        }
        let known = self.state.slot(slot);
        let val = if known.is_owned() {
            self.borrow_slot(slot)
        } else {
            let mut val = Val { gone: None, ..(*known).clone() };
            if !val.held.is_empty() && self.ctx.types.is_aggregate(&expr.ty) {
                // The way to borrows of objects that moved into this struct.
                val.add_loan(Loan::new(Root::Slot(slot), Reach::Via, self.ctx.types.id(&expr.ty), None));
            }
            val
        };
        Ok(Res { expr: expr.clone(), val })
    }

    /// `a.b.c` where `b` is a value struct inside the object `a`: returns `a`
    /// and the offset of `c` in it.
    pub(super) fn inner_field<'e>(&self, base: &'e TExpr, offset: usize) -> Option<(&'e TExpr, usize)> {
        let (mut at, mut total) = (base, offset);
        while self.ctx.types.is_aggregate(&at.ty) {
            let TExprKind::FieldLoad { base, offset, .. } = &at.kind else { return None };
            if self.ctx.types.is_data_enum(&at.ty) {
                return None;
            }
            (at, total) = (base, total + offset);
        }
        (total != offset || !std::ptr::eq(at, base)).then_some((at, total))
    }

    pub(super) fn load_field(
        &mut self,
        base: &Res,
        offset: usize,
        ty: &Type,
        span: Span,
    ) -> Result<Val, CompileError> {
        let types = self.ctx.types;
        if !types.tracks(ty) || base.val.is_nothing() {
            return Ok(Val::none());
        }
        let base_ty = &base.expr.ty;
        let mut out =
            Val { raw: base.val.raw, lent: types.is_data_enum(ty), id: self.fresh_id(), ..Val::none() };
        let id = types.id(ty);
        if types.is_aggregate(base_ty) {
            out.literal = base.val.literal;
            let whole = types.id(base_ty);
            // What another payload borrows does not matter here.
            let other = types.is_data_enum(base_ty) && base.val.is_other_payload(id);
            for loan in base.val.loans.iter().filter(|l| !other || l.ty == whole) {
                if loan.ty != whole {
                    let fits = loan.reach.is_tied() || types.is_data_enum(base_ty) || self.related(loan.ty, id);
                    if fits {
                        out.add_loan(*loan);
                    }
                } else if !loan.reach.is_tied() {
                    out.add_loan(Loan { ty: id, ..*loan });
                } else if types.is_data_enum(base_ty) && types.is_aggregate(ty) && !types.has_drop(ty) {
                    // The enum has a copy of this payload and owns nothing in it.
                    for (_, leaf) in types.leaves(ty) {
                        self.load_plain(loan, None, types.id(&leaf), &mut out);
                    }
                } else if types.is_data_enum(base_ty) {
                    let pointer = matches!(ty, Type::Pointer(_) | Type::Slice(_) | Type::Ptr) || types.is_owner(ty);
                    if !(pointer && self.lends_payload(loan.root)) {
                        out.add_loan(Loan { reach: Reach::Inside, ty: id, ..*loan });
                    }
                } else {
                    self.load_inner(loan, offset, ty, &mut out);
                }
            }
            return self.live_value(out, span);
        }
        let owned = types.owns_field(base_ty, offset);
        out.buffer = types.is_buffer(base_ty, offset);
        let cells = types.is_cell_buffer(base_ty, offset);
        for loan in &base.val.loans {
            if owned && !self.is_arena(loan.root) {
                let part = loan.part(Some(offset), id);
                let buffer = cells && part.reach == Reach::Inside;
                out.add_loan(if buffer { Loan { reach: Reach::Cells, ..part } } else { part });
            } else {
                self.load_inner(loan, offset, ty, &mut out);
            }
        }
        self.inherit(&base.val, types.id(base_ty), id, &mut out);
        self.live_value(out, span)
    }

    /// A plain field, or all fields of a value struct that lies there.
    fn load_inner(&mut self, object: &Loan, offset: usize, ty: &Type, out: &mut Val) {
        for (rel, leaf) in self.ctx.types.leaves(ty) {
            self.load_plain(object, Some(offset + rel), self.ctx.types.id(&leaf), out);
        }
    }

    /// `source` is the expression that `base` came from.
    pub(super) fn load_element(
        &mut self,
        base: &Res,
        source: &TExpr,
        ty: &Type,
        is_slice: bool,
        span: Span,
    ) -> Result<Val, CompileError> {
        let types = self.ctx.types;
        if !types.tracks(ty) || base.val.is_nothing() {
            return Ok(Val::none());
        }
        let mut out =
            Val { raw: base.val.raw, lent: types.is_data_enum(ty), id: self.fresh_id(), ..Val::none() };
        // A row of a constant table.
        out.literal = base.val.literal && matches!(ty, Type::Slice(_));
        for loan in &base.val.loans {
            match loan.reach {
                // Behind a plain pointer, but it belongs to what holds it.
                Reach::Via | Reach::Beyond
                    if types.is_owning_slice(loan.ty) || types.has_drop(ty) && self.is_cells(source) =>
                {
                    out.add_loan(loan.part(None, types.id(ty)));
                }
                Reach::Via | Reach::Beyond => self.load_plain(loan, None, types.id(ty), &mut out),
                Reach::Cells if types.has_drop(ty) => {
                    out.cell |= self.manages_cells;
                    out.add_loan(Loan { reach: Reach::Inside, ty: types.id(ty), ..*loan });
                }
                Reach::Whole | Reach::Inside if types.is_owning_slice(loan.ty) => {
                    out.add_loan(Loan { reach: Reach::Inside, ty: types.id(ty), ..*loan });
                }
                _ => {
                    // The buffer is an `own *T` field, so its elements belong to
                    // the programmer who wrote the container. A struct behind
                    // any other field dies with the object.
                    let in_place = !is_slice && types.is_owner(ty);
                    let is_free = !in_place || base.val.buffer && !base.val.mixed;
                    out.cell |= loan.reach == Reach::Inside && !is_slice && is_free;
                    if in_place && loan.reach.is_tied() && !self.is_arena(loan.root) {
                        let field = if loan.reach == Reach::Whole { None } else { loan.field };
                        out.add_loan(Loan { reach: Reach::Inside, ty: types.id(ty), field, ..*loan });
                        continue;
                    }
                    self.load_plain(loan, None, types.id(ty), &mut out);
                }
            }
        }
        self.inherit(&base.val, types.id(&base.expr.ty), types.id(ty), &mut out);
        self.live_value(out, span)
    }

    /// True for the element buffer of a `Vec` or `Map`.
    fn is_cells(&self, buffer: &TExpr) -> bool {
        matches!(&buffer.kind, TExprKind::FieldLoad { base, offset, .. }
            if self.ctx.types.is_cell_buffer(&base.ty, *offset))
    }

    /// True for an enum variable that borrows its pointer payload.
    fn lends_payload(&self, root: Root) -> bool {
        matches!(root, Root::Slot(slot) if self.state.slot(slot).owns == Owns::No)
    }

    /// A pointer stored without ownership: whatever the analysis saw being
    /// stored there, or a pointer it knows nothing about.
    pub(super) fn load_plain(&mut self, object: &Loan, offset: Option<usize>, id: TyId, out: &mut Val) {
        let mut found = Val::none();
        let known = self.load_held(object, offset, id, None, &mut found);
        if self.is_arena(object.root) {
            if !known {
                found.add_loan(Loan::new(object.root, Reach::Inside, id, None));
            }
        } else if let Some(unknown) = self.unknown_pointer(object, offset, id) {
            // Of a local with nothing but known pointers, all of them are found.
            if found.loans.is_empty() || !self.is_nowhere(&unknown) {
                found.add_loan(unknown);
            }
        }
        // A node that is still there does not point to those that are gone.
        let chain = match (object.root, object.field) {
            (Root::Param(param), Some(field)) if object.reach.is_tied() => {
                let release = Release { param, via: false, field: Some(field), chain: true };
                (object.reach != Reach::Whole).then_some(release)
            }
            _ => None,
        };
        for loan in found.loans {
            self.read_unknown(loan, chain, out);
        }
        if out.dead.is_none() {
            out.dead = found.dead;
        }
    }

    /// The part of a plain load that the caller may know more about. None if
    /// the field got a new value in this function.
    pub(super) fn unknown_pointer(&self, object: &Loan, offset: Option<usize>, id: TyId) -> Option<Loan> {
        let field = if object.reach == Reach::Whole { offset } else { object.field };
        let root = self.origin(object.root);
        if !object.reach.is_tied() {
            return Some(Loan::new(root, Reach::Beyond, id, field));
        }
        let replaced = match (object.root, field) {
            (Root::Param(param), Some(offset)) => self.state.replaced.contains(&Fresh { param, part: None, offset }),
            _ => false,
        };
        (!replaced && !self.is_fresh(object, offset)).then(|| Loan::new(root, Reach::Via, id, field))
    }

    /// An owned parameter came from the caller, who knows its plain pointers.
    pub(super) fn origin(&self, root: Root) -> Root {
        let Root::Slot(slot) = root else { return root };
        self.func.params.iter().position(|p| p.1 == slot).map_or(root, Root::Param)
    }

    /// The other way round: what holds the borrows of a parameter's object.
    pub(super) fn holder_root(&self, root: Root) -> Root {
        match root {
            Root::Param(index) if self.state.slot(self.func.params[index].1).is_owned() => {
                Root::Slot(self.func.params[index].1)
            }
            _ => root,
        }
    }

    /// The borrows seen being stored in the object. False if there are none.
    pub(super) fn load_held(
        &self,
        object: &Loan,
        offset: Option<usize>,
        id: TyId,
        trusted: Option<&Trusted>,
        out: &mut Val,
    ) -> bool {
        let place = Place { offset: self.field_in(object, offset), at: self.plain_field(object.ty, offset) };
        let holder = self.state.root(object.root);
        let mut known = self.load_entries(&holder.held, object.root, place, id, trusted, out);
        if let Some(part) = object.field.filter(|_| !object.reach.is_tied()) {
            // The way began in a part with an owner. That object brought along
            // what the ones behind its own plain fields borrow.
            if self.type_of(object.root).is_some_and(|ty| self.ctx.types.owns_field(ty, part)) {
                let place = Place { offset: Some(part), ..place };
                known |= self.load_entries(&holder.held, object.root, place, id, trusted, out);
            }
        }
        let lost = offset.and_then(|at| self.state.ownerless.lost(&self.place_of(object, at)?));
        if out.dead.is_none() {
            out.dead = lost.cloned();
        }
        let own = self.holder_root(object.root);
        if own != object.root {
            known |= self.load_entries(&self.state.root(own).held, own, place, id, trusted, out);
        }
        if let Root::Param(index) = object.root {
            // Two parameters may be the same object.
            let ty = &self.func.params[index].2;
            for (other, _) in self.func.params.iter().enumerate().filter(|(i, p)| *i != index && p.2 == *ty) {
                let other = Root::Param(other);
                known |= self.load_entries(&self.state.root(other).held, other, place, id, trusted, out);
            }
        }
        known
    }

    /// The field of the root's object that leads to `offset` of the object at
    /// `object`. The holder of a payload is the enum, but it knows the fields
    /// of the payload.
    pub(super) fn field_in(&self, object: &Loan, offset: Option<usize>) -> Option<usize> {
        match object.reach {
            Reach::Whole => offset,
            Reach::Inside if object.field.is_none() && self.is_only_payload(object) => offset,
            Reach::Inside | Reach::Cells => object.field,
            Reach::Via | Reach::Beyond => Some(BEYOND),
        }
    }

    /// The root is an enum, and nothing in it but its payload has this type.
    fn is_only_payload(&self, object: &Loan) -> bool {
        let types = self.ctx.types;
        self.type_of(object.root).is_some_and(|holder| {
            types.payloads(holder).any(|p| types.id(p) == object.ty)
                && !types.payloads(holder).any(|p| types.contains(types.id(p), object.ty))
        })
    }

    /// None if the field owns its value: what is read lies somewhere behind it.
    pub(super) fn plain_field(&self, object: TyId, offset: Option<usize>) -> Option<(TyId, usize)> {
        let is_plain = |at: &usize| !self.ctx.types.owns_field(&self.ctx.types.name(object), *at);
        offset.filter(is_plain).map(|at| (object, at))
    }

    pub(super) fn load_entries(
        &self,
        held: &[Held],
        root: Root,
        place: Place,
        id: TyId,
        trusted: Option<&Trusted>,
        out: &mut Val,
    ) -> bool {
        let mut known = false;
        let left_out = |h: &&Held| match (trusted, h.loan) {
            (Some(trusted), Some(loan)) if h.is_own() && trusted.root == root => {
                trusted.nodes.contains(&loan.ty) && (trusted.any_node || loan.reach != Reach::Whole)
            }
            _ => false,
        };
        for entry in held.iter().filter(|h| !left_out(h)) {
            if place.may_have(entry) && self.readable(entry.ty, id) {
                known = true;
                if let Some(mut loan) = entry.loan {
                    if loan.root == Root::Holder {
                        loan.root = root;
                    }
                    if loan.ty == UNKNOWN {
                        loan.ty = id;
                    }
                    if id == ANY && entry.ty != UNKNOWN && !self.related(loan.ty, entry.ty) {
                        // What is stored there borrows this through others.
                        loan = self.hidden(loan, ANY);
                    }
                    out.add_loan(loan);
                }
                if out.dead.is_none() {
                    out.dead = entry.dead.clone();
                }
            }
        }
        known
    }

    /// Can a field of type `stored` be read as `read`? A `ptr` field is only
    /// read as `ptr`, while the types of a caller's fields may be unknown.
    fn readable(&self, stored: TyId, read: TyId) -> bool {
        match stored {
            UNKNOWN => true,
            ANY => read == ANY || self.ctx.types.pointers_in(read).contains(&ANY),
            _ => self.related(stored, read),
        }
    }

    /// Can a value stored as one type be read as the other? Structs stored by
    /// value carry pointers of other types.
    pub(super) fn related(&self, stored: TyId, read: TyId) -> bool {
        if stored == read || [stored, read].iter().any(|ty| [ANY, HIDDEN].contains(ty)) {
            return true;
        }
        let read = self.ctx.types.pointers_in(read);
        self.ctx.types.pointers_in(stored).iter().any(|ty| *ty == ANY || read.contains(ty) || read.contains(&ANY))
    }

    fn live_value(&mut self, val: Val, span: Span) -> Result<Val, CompileError> {
        if let Some(dead) = &val.dead {
            self.lend_at(dead.span);
            return Err(self.dead_error("the value stored here", dead, span));
        }
        Ok(val)
    }
}

/// The field to read: of the holder, and of the object that is there.
#[derive(Clone, Copy)]
pub(super) struct Place {
    pub offset: Option<usize>,
    pub at: Option<(TyId, usize)>,
}

impl Place {
    /// Another field of an object of this type is another place.
    fn may_have(&self, entry: &Held) -> bool {
        let is_other = |(ty, offset): (TyId, usize)| entry.at.is_some_and(|s| s.ty == ty && s.offset != offset);
        may_match(entry.offset, self.offset) && !self.at.is_some_and(is_other)
    }
}

/// `base` again, with `object` in place of the part of it that is `source`.
pub(super) fn with_object(base: &TExpr, source: &TExpr, object: TExpr) -> TExpr {
    match &base.kind {
        TExprKind::FieldLoad { base: inner, offset, field_ty } if !std::ptr::eq(base, source) => {
            let inner = Box::new(with_object(inner, source, object));
            let kind = TExprKind::FieldLoad { base: inner, offset: *offset, field_ty: field_ty.clone() };
            TExpr { kind, ..base.clone() }
        }
        _ => object,
    }
}

/// `a.b` read twice names the same place if `a` is a local.
pub(super) fn same_place(base: &TExpr, offset: usize, value: &TExpr) -> bool {
    match (&base.kind, super::super::walk::direct_field(value)) {
        (TExprKind::LoadLocal(slot), Some((other, at))) => *slot == other && at == offset,
        _ => false,
    }
}

/// The same for `a[i]` if `a` is a local, and `i` a local or a number.
pub(super) fn same_element(base: &TExpr, index: &TExpr, value: &TExpr) -> bool {
    let TExprKind::IndexLoad { base: other, index: at, .. } = &value.kind else { return false };
    let same = |a: &TExpr, b: &TExpr| match (&a.kind, &b.kind) {
        (TExprKind::LoadLocal(a), TExprKind::LoadLocal(b)) => a == b,
        (TExprKind::IntLit(a), TExprKind::IntLit(b)) => a == b,
        _ => false,
    };
    matches!(base.kind, TExprKind::LoadLocal(_)) && same(base, other) && same(index, at)
}
