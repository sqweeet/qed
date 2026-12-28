//! Reading memory: what a loaded value owns and borrows.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::super::types::TyId;
use super::super::value::{Loan, Owns, Reach, Root, Val};
use super::{Analyzer, Res};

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
            Val { gone: None, ..(*known).clone() }
        };
        Ok(Res { expr: expr.clone(), val })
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
            for loan in &base.val.loans {
                if loan.ty != whole || loan.reach == Reach::Via {
                    out.add_loan(*loan);
                } else if types.is_data_enum(base_ty) {
                    let pointer = matches!(ty, Type::Pointer(_) | Type::Slice(_) | Type::Ptr);
                    if !(pointer && self.lends_payload(loan.root)) {
                        out.add_loan(Loan { reach: Reach::Inside, ty: id, ..*loan });
                    }
                } else {
                    self.load_plain(loan, Some(offset), id, &mut out);
                }
            }
            return self.live_value(out, span);
        }
        let owned = types.owns_field(base_ty, offset);
        let cells = types.is_cell_buffer(base_ty, offset);
        for loan in &base.val.loans {
            if loan.reach == Reach::Via {
                self.load_plain(loan, None, id, &mut out);
            } else if owned && !self.is_arena(loan.root) {
                let reach = if cells { Reach::Cells } else { Reach::Inside };
                let field = if loan.reach == Reach::Whole { Some(offset) } else { loan.field };
                out.add_loan(Loan { root: loan.root, reach, ty: id, field });
            } else {
                let offset = (loan.reach == Reach::Whole).then_some(offset);
                self.load_plain(loan, offset, id, &mut out);
            }
        }
        self.live_value(out, span)
    }

    pub(super) fn load_element(
        &mut self,
        base: &Res,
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
        for loan in &base.val.loans {
            match loan.reach {
                Reach::Via => self.load_plain(loan, None, types.id(ty), &mut out),
                Reach::Cells if types.has_drop(ty) => {
                    out.cell |= self.manages_cells;
                    out.add_loan(Loan { reach: Reach::Inside, ty: types.id(ty), ..*loan });
                }
                Reach::Whole | Reach::Inside if types.is_str_slice(loan.ty) => {
                    out.add_loan(Loan { reach: Reach::Inside, ty: types.id(ty), ..*loan });
                }
                _ => {
                    // The buffer is an `own *T` field, so its elements belong to
                    // the programmer who wrote the container.
                    out.cell |= loan.reach == Reach::Inside && !is_slice;
                    self.load_plain(loan, None, types.id(ty), &mut out);
                }
            }
        }
        self.live_value(out, span)
    }

    /// True for an enum variable that borrows its pointer payload.
    fn lends_payload(&self, root: Root) -> bool {
        matches!(root, Root::Slot(slot) if self.state.slot(slot).owns == Owns::No)
    }

    /// A pointer stored without ownership: whatever the analysis saw being
    /// stored there, or a pointer it knows nothing about. Without an offset it
    /// may be any plain field of the object.
    pub(super) fn load_plain(&self, object: &Loan, offset: Option<usize>, id: TyId, out: &mut Val) {
        let arena = self.is_arena(object.root);
        if !arena {
            out.add_loan(Loan { root: object.root, reach: Reach::Via, ty: id, field: None });
        }
        let known = self.load_held(object.root, offset, id, out);
        if arena && !known {
            out.add_loan(Loan { root: object.root, reach: Reach::Inside, ty: id, field: None });
        }
    }

    /// The borrows seen being stored in the object, also those that lead back
    /// into it. False if there are none.
    pub(super) fn load_held(&self, root: Root, offset: Option<usize>, id: TyId, out: &mut Val) -> bool {
        let holder = self.state.root(root);
        let mut known = holder.loops.iter().any(|&ty| self.related(ty, id));
        if known {
            out.add_loan(Loan { root, reach: Reach::Inside, ty: id, field: None });
        }
        for entry in &holder.held {
            let same_field = offset.is_none() || entry.offset.is_none() || entry.offset == offset;
            if same_field && self.related(entry.ty, id) {
                known = true;
                if let Some(loan) = entry.loan {
                    out.add_loan(loan);
                }
                if out.dead.is_none() {
                    out.dead = entry.dead.clone();
                }
            }
        }
        known
    }

    /// Can a value stored as one type be read as the other? Structs stored by
    /// value carry pointers of other types.
    fn related(&self, stored: TyId, read: TyId) -> bool {
        stored == read || self.ctx.types.hides_pointers(stored) || self.ctx.types.hides_pointers(read)
    }

    fn live_value(&self, val: Val, span: Span) -> Result<Val, CompileError> {
        match &val.dead {
            Some(dead) => Err(self.dead_error("the value stored here", dead, span)),
            None => Ok(val),
        }
    }
}

/// `a.b` read twice names the same place if `a` is a local.
pub(super) fn same_place(base: &TExpr, offset: usize, value: &TExpr) -> bool {
    match (&base.kind, super::super::walk::direct_field(value)) {
        (TExprKind::LoadLocal(slot), Some((other, at))) => *slot == other && at == offset,
        _ => false,
    }
}
