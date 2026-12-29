//! `base[index]` on slices, raw pointers and `std.vec.Vec`. See `map.rs` for maps.
//!
//! `v[i]` is `v.get(i)` and `v[i] = x` is `v.set(i, x)`, so both have the
//! contracts of these methods. An element that is a struct by value can also be
//! changed where it is: `v[i].x = 5` works on the buffer, not on a copy.
use crate::diagnostics::{CompileError, Span};
use crate::sema::effects::has_effects;
use crate::sema::ir::*;
use crate::syntax::ast::{AssignOp, Expr, Type};

use super::place::after_setup;
use super::FnChecker;

/// Where a `Vec` keeps its elements.
#[derive(Clone)]
pub(super) struct VecLayout {
    pub data: usize,
    pub len: usize,
    pub elem: Type,
}

impl FnChecker<'_> {
    pub(super) fn vec_layout(&self, ty: &Type) -> Option<VecLayout> {
        let Type::Pointer(object) = ty else { return None };
        let Type::Struct(Some(module), name) = object.as_ref() else { return None };
        let layout = self.struct_layouts.get(&format!("{module}::{name}"))?;
        let (data, len, elem) = layout.live_elems.clone()?;
        Some(VecLayout { data, len, elem })
    }

    pub(super) fn check_index(&mut self, base: &Expr, index: &Expr, span: Span) -> Result<TExpr, CompileError> {
        let place = self.check_expr(base)?;
        if let Some((key, _)) = self.map_layout(&place.ty) {
            let key = self.check_map_key(index, &key)?;
            return self.container_call("at", vec![place, key], span);
        }
        let index = self.check_index_value(index)?;
        if self.vec_layout(&place.ty).is_some() {
            return self.container_call("get", vec![place, index], span);
        }
        if place.ty == Type::Str {
            return self.check_text_index(place, index, span);
        }
        let (elem_ty, is_slice) = self.element_type(&place.ty, base.span)?;
        Ok(load(place, index, elem_ty, is_slice, span))
    }

    pub(super) fn check_index_assign(
        &mut self,
        (base, index): (&Expr, &Expr),
        op: AssignOp,
        value: &Expr,
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let place = self.check_expr(base)?;
        if let Some((key, value_ty)) = self.map_layout(&place.ty) {
            let key = self.check_map_key(index, &key)?;
            return self.check_map_assign(place, key, (op, value), &value_ty, span);
        }
        let index = self.check_index_value(index)?;
        let vec = self.vec_layout(&place.ty);
        let (elem_ty, is_slice) = match &vec {
            Some(vec) => (vec.elem.clone(), false),
            None => self.element_type(&place.ty, base.span)?,
        };
        let rhs = self.check_expr_expected(value, Some(&elem_ty))?;
        let mut setup = Vec::new();
        let later = has_effects(&rhs) || has_effects(&place);
        let place = self.settle_indices(place, later || has_effects(&index), &mut setup);
        let index = self.settle_index(index, later, &mut setup);
        let (place, rhs) = self.settle_compound(place, op, rhs, &mut setup);
        let current = match &vec {
            Some(_) => self.container_call("get", vec![place.clone(), index.clone()], span)?,
            None => load(place.clone(), index.clone(), elem_ty.clone(), is_slice, span),
        };
        let value = self.build_assign_value(current, &elem_ty, op, rhs, span)?;
        let value = self.settle_value(value, &place, &elem_ty, &mut setup);
        let store = match vec {
            Some(_) => TStmt::Expr(self.container_call("set", vec![place, index, value], span)?),
            None => TStmt::StoreIndex { base: place, index, elem_ty, is_slice, check_bounds: false, value, span },
        };
        Ok(after_setup(setup, store))
    }

    fn check_index_value(&mut self, index: &Expr) -> Result<TExpr, CompileError> {
        let value = self.check_expr(index)?;
        if value.ty == Type::Int {
            return Ok(value);
        }
        Err(self.err("E0301", index.span, format!("array index must be 'int', found '{}'", value.ty)))
    }

    /// The type of an element, and whether its bounds are known.
    fn element_type(&self, ty: &Type, span: Span) -> Result<(Type, bool), CompileError> {
        match ty {
            Type::Pointer(inner) => Ok((inner.as_ref().clone(), false)),
            Type::Slice(inner) => Ok((inner.as_ref().clone(), true)),
            other => {
                Err(if *other == Type::Str {
                    self.err("E0315", span, "the bytes of a 'str' cannot change")
                        .with_hint("change a copy: `let copy = s.bytes();`, and make a text of it with `to_str` from std.bytes")
                } else {
                    self.err("E0315", span, format!("cannot index value of type '{other}'"))
                })
            }
        }
    }

    /// Calls a method of a `Vec` or a `Map`, which is the first argument.
    pub(super) fn container_call(&self, method: &str, args: Vec<TExpr>, span: Span) -> Result<TExpr, CompileError> {
        let sig = match &args[0].ty {
            Type::Pointer(object) => match object.as_ref() {
                Type::Struct(Some(module), name) => module[1..]
                    .parse::<usize>()
                    .ok()
                    .and_then(|id| self.sigs[id].get(&format!("__impl_{name}__{method}"))),
                _ => None,
            },
            _ => None,
        };
        let Some(sig) = sig else {
            return Err(self.err("E0317", span, format!("the container has no method '{method}'")));
        };
        let kind = TExprKind::Call {
            target_sym: sig.sym_name.clone(),
            callee_key: sig.key.clone(),
            args,
            ret_is_i32: false,
            runtime_requires: Vec::new(),
        };
        Ok(TExpr { kind, ty: sig.return_type.clone(), span })
    }

    /// Lets `v[i].x = 5` and `v[i].method()` reach the element in the buffer.
    /// False: the struct is a copy that only this expression sees.
    pub(super) fn reach_in_place(&self, object: &mut TExpr) -> Result<bool, CompileError> {
        if !object.ty.is_value_aggregate(self.struct_layouts) {
            return Ok(true);
        }
        let span = object.span;
        let args = match &mut object.kind {
            TExprKind::LoadLocal(_) | TExprKind::IndexLoad { .. } => return Ok(true),
            TExprKind::FieldLoad { base, .. } => return self.reach_in_place(base),
            TExprKind::Call { callee_key, args, .. } if callee_key.ends_with("__get") => args,
            _ => return Ok(false),
        };
        let Some(vec) = self.vec_layout(&args[0].ty) else { return Ok(false) };
        if has_effects(&args[0]) {
            return Err(self
                .err("E0301", span, "an element of a vector that a call returns cannot be used in place")
                .with_hint("give the vector a name first: `let items = ...;`"));
        }
        let args = std::mem::take(args);
        let data = Type::Pointer(Box::new(vec.elem.clone()));
        let base = TExpr {
            kind: TExprKind::FieldLoad { base: Box::new(args[0].clone()), offset: vec.data, field_ty: data.clone() },
            ty: data,
            span,
        };
        let index = self.container_call("check_index", args, span)?;
        *object = load(base, index, vec.elem, false, span);
        Ok(true)
    }
}

/// The index of an element inside the buffer of a `Vec`, before its check.
pub(super) fn unchecked_index(index: &mut TExpr) -> &mut TExpr {
    let is_check = matches!(&index.kind, TExprKind::Call { callee_key, .. } if callee_key.ends_with("__check_index"));
    if !is_check {
        return index;
    }
    let TExprKind::Call { args, .. } = &mut index.kind else { unreachable!("checked above") };
    &mut args[1]
}

fn load(base: TExpr, index: TExpr, elem_ty: Type, is_slice: bool, span: Span) -> TExpr {
    TExpr {
        kind: TExprKind::IndexLoad {
            base: Box::new(base),
            index: Box::new(index),
            elem_ty: elem_ty.clone(),
            is_slice,
            check_bounds: false,
        },
        ty: elem_ty,
        span,
    }
}
