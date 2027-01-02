//! `move a.b` and `move a[i]`: the value leaves, and its place is left empty.
use crate::diagnostics::CompileError;
use crate::prover::checks::Check;
use crate::prover::effects::Effects;
use crate::prover::linear::LinExpr;
use crate::prover::prepare::is_replaced;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::{FnVerifier, SymState, SymVal};

impl<'a> FnVerifier<'a> {
    pub(super) fn take(&mut self, place: &'a TExpr, state: &mut SymState) -> Result<SymVal, CompileError> {
        let span = place.span;
        let mut lost = Effects::default();
        let val = match &place.kind {
            TExprKind::FieldLoad { base, offset, field_ty } => {
                let owner = self.eval(base, state)?;
                self.check_not_null(&owner, span)?;
                if let SymVal::Obj(obj) = owner {
                    let val = self.load_field(state, obj, *offset, field_ty);
                    let val = self.own_copy(state, val, field_ty);
                    self.empty_field(state, obj, *offset, field_ty);
                    return Ok(val);
                }
                self.world.store_field(&base.ty, *offset, field_ty, &mut lost);
                self.place(state, &owner, "__qed_field", field_ty)
            }
            TExprKind::IndexLoad { base, index, elem_ty, is_slice, .. } => {
                let mut from = self.eval(base, state)?;
                let at = self.eval(index, state)?;
                if is_replaced(self.world, base, std::slice::from_ref(index)) {
                    from = SymVal::Opaque;
                }
                self.access(state, &from, &at, elem_ty, *is_slice, (span, Check::Load))?;
                self.world.store_elem(elem_ty, &mut lost);
                self.place(state, &from, "__qed_elem", elem_ty)
            }
            _ => return self.eval(place, state),
        };
        let val = self.own_copy(state, val, &place.ty);
        self.forget(state, &lost, None);
        Ok(val)
    }

    /// A struct that left its place no longer changes with it.
    fn own_copy(&mut self, state: &mut SymState, val: SymVal, ty: &Type) -> SymVal {
        match self.world.struct_id(ty) {
            Some(id) => SymVal::Obj(self.copy_struct(state, &val, id)),
            None => val,
        }
    }

    /// The memory pass writes null here, or a slice without elements.
    fn empty_field(&mut self, state: &mut SymState, obj: usize, offset: usize, ty: &Type) {
        if let Some(id) = self.world.struct_id(ty) {
            let inner = self.inline_object(obj, offset, id);
            for (_, ty, offset) in self.world.structs[id].fields.clone() {
                self.empty_field(state, inner, offset, &ty);
            }
            return;
        }
        let nothing = match ty {
            Type::Slice(_) => SymVal::Slice(LinExpr::constant(0)),
            Type::Pointer(_) | Type::Str | Type::Ptr => SymVal::Null,
            _ => SymVal::Opaque,
        };
        self.store_field(state, obj, offset, ty, nothing);
    }
}
