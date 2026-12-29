use std::collections::HashMap;

use crate::sema::externs::as_value;
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::*;
use crate::sema::types::{canonical_struct_key, resolve_type, validate_value_type};
use crate::syntax::ast::*;

use super::FnChecker;

impl<'a> FnChecker<'a> {
    pub fn check_expr(&mut self, expr: &Expr) -> Result<TExpr, CompileError> {
        let span = expr.span;
        match &expr.kind {
            ExprKind::IntLit(v) => Ok(TExpr { kind: TExprKind::IntLit(*v), ty: Type::Int, span }),
            ExprKind::FloatLit(v) => Ok(TExpr { kind: TExprKind::FloatLit(*v), ty: Type::Float, span }),
            ExprKind::BoolLit(b) => Ok(TExpr { kind: TExprKind::BoolLit(*b), ty: Type::Bool, span }),
            ExprKind::StrLit(s) => Ok(TExpr { kind: TExprKind::StrLit(s.clone()), ty: Type::Str, span }),
            ExprKind::NullLit => Ok(TExpr { kind: TExprKind::NullLit, ty: Type::Null, span }),
            ExprKind::Var(name) => {
                if let Some((slot, ty)) = self.lookup_var(name) {
                    return Ok(TExpr { kind: TExprKind::LoadLocal(slot), ty, span });
                }
                if let Some(cv) = self.consts.get(&(self.module.id, name.clone())) {
                    return Ok(self.const_val_to_expr(cv, span));
                }
                if let Some(&(target_mod, _)) = self.module.imported_symbols.get(name) {
                    if let Some(cv) = self.consts.get(&(target_mod, name.clone())) {
                        return Ok(self.const_val_to_expr(cv, span));
                    }
                    if let Some(te) = self.make_fn_ref(target_mod, name, span)? {
                        return Ok(te);
                    }
                }
                if self.sigs[self.module.id].contains_key(name) {
                    if let Some(te) = self.make_fn_ref(self.module.id, name, span)? {
                        return Ok(te);
                    }
                }
                Err(self.err("E0309", span, format!("undefined variable or constant '{}'", name)))
            }
            ExprKind::Unary { op, expr: inner } => {
                let tinner = self.check_expr(inner)?;
                match op {
                    UnaryOp::Neg => {
                        if !matches!(tinner.ty, Type::Int | Type::Float) {
                            return Err(self.err(
                                "E0301",
                                span,
                                format!("unary '-' requires 'int' or 'float', found '{}'", tinner.ty),
                            ));
                        }
                        let ty = tinner.ty.clone();
                        Ok(TExpr {
                            kind: TExprKind::Unary { op: UnaryOp::Neg, expr: Box::new(tinner) },
                            ty,
                            span,
                        })
                    }
                    UnaryOp::Not => {
                        if tinner.ty != Type::Bool {
                            return Err(self.err(
                                "E0301",
                                span,
                                format!("unary '!' requires 'bool', found '{}'", tinner.ty),
                            ));
                        }
                        Ok(TExpr {
                            kind: TExprKind::Unary { op: UnaryOp::Not, expr: Box::new(tinner) },
                            ty: Type::Bool,
                            span,
                        })
                    }
                    UnaryOp::BitNot => {
                        if !tinner.ty.is_integer() {
                            return Err(self.err(
                                "E0301",
                                span,
                                format!("unary '~' requires 'int' or 'u8', found '{}'", tinner.ty),
                            ));
                        }
                        let ty = tinner.ty.clone();
                        Ok(TExpr {
                            kind: TExprKind::Unary { op: UnaryOp::BitNot, expr: Box::new(tinner) },
                            ty,
                            span,
                        })
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs } => self.check_binary(*op, lhs, rhs, span),
            ExprKind::Cast { expr: inner, target_ty } => {
                let tinner = self.check_expr(inner)?;
                let resolved = resolve_type(
                    self.module,
                    target_ty,
                    span,
                    self.struct_exists,
                    self.enums,
                    false,
                )?;
                validate_value_type(self.module, &resolved, span, false)?;

                let from_is_data_enum = matches!(&tinner.ty, Type::Enum(k, _)
                    if self.find_enum_def_by_key(k).map(|e| e.is_data).unwrap_or(false));
                let to_is_data_enum = matches!(&resolved, Type::Enum(k, _)
                    if self.find_enum_def_by_key(k).map(|e| e.is_data).unwrap_or(false));
                if from_is_data_enum || to_is_data_enum {
                    return Err(self
                        .err(
                            "E0314",
                            span,
                            format!("cannot cast '{}' to '{}': data-carrying enums have no integer cast", tinner.ty, resolved),
                        )
                        .with_hint("use `match` to inspect a data-carrying enum variant"));
                }
                let valid = tinner.ty == resolved
                    || (tinner.ty.is_numeric() && resolved.is_numeric())
                    || (tinner.ty == Type::Bool && resolved.is_integer())
                    || (matches!(tinner.ty, Type::Enum(_, _)) && resolved == Type::Int)
                    || (tinner.ty == Type::Int && matches!(resolved, Type::Enum(_, _)))
                    || (tinner.ty.is_pointer_like() && resolved.is_pointer_like())
                    || (tinner.ty == Type::Str && resolved.is_pointer_like())
                    || (tinner.ty.is_pointer_like() && resolved == Type::Str);

                if !valid {
                    return Err(self.err(
                        "E0314",
                        span,
                        format!("cannot cast '{}' to '{}'", tinner.ty, resolved),
                    ));
                }
                let from_ty = tinner.ty.clone();
                Ok(TExpr {
                    kind: TExprKind::Cast {
                        expr: Box::new(tinner),
                        from_ty,
                        to_ty: resolved.clone(),
                    },
                    ty: resolved,
                    span,
                })
            }
            ExprKind::Index { base, index } => {
                let tbase = self.check_expr(base)?;
                let tidx = self.check_expr(index)?;
                if tidx.ty != Type::Int {
                    return Err(self.err(
                        "E0301",
                        index.span,
                        format!("array index must be 'int', found '{}'", tidx.ty),
                    ));
                }
                let (elem_ty, is_slice) = match &tbase.ty {
                    Type::Pointer(inner) => (inner.as_ref().clone(), false),
                    Type::Slice(inner) => (inner.as_ref().clone(), true),
                    other => {
                        return Err(self.err(
                            "E0315",
                            base.span,
                            format!("cannot index value of type '{}'", other),
                        ));
                    }
                };
                Ok(TExpr {
                    kind: TExprKind::IndexLoad {
                        base: Box::new(tbase),
                        index: Box::new(tidx),
                        elem_ty: elem_ty.clone(),
                        is_slice,
                        check_bounds: false,
                    },
                    ty: elem_ty,
                    span,
                })
            }
            ExprKind::FieldAccess { base, field } => self.check_field_or_const_or_enum(base, field, span),
            ExprKind::NewArray { elem_ty, len } => {
                let resolved_elem = resolve_type(
                    self.module,
                    elem_ty,
                    span,
                    self.struct_exists,
                    self.enums,
                    false,
                )?;
                validate_value_type(self.module, &resolved_elem, span, false)?;
                self.ensure_value_copyable(&resolved_elem, span)?;
                let tlen = self.check_expr(len)?;
                if tlen.ty != Type::Int {
                    return Err(self.err(
                        "E0301",
                        len.span,
                        format!("array length must be 'int', found '{}'", tlen.ty),
                    ));
                }
                Ok(TExpr {
                    kind: TExprKind::NewArray {
                        elem_ty: resolved_elem.clone(),
                        len: Box::new(tlen),
                        check_non_neg: false,
                        arena_slot: None,
                    },
                    ty: Type::Pointer(Box::new(resolved_elem)),
                    span,
                })
            }
            ExprKind::MakeSlice { elem_ty, len } => {
                let resolved_elem = resolve_type(
                    self.module,
                    elem_ty,
                    span,
                    self.struct_exists,
                    self.enums,
                    false,
                )?;
                validate_value_type(self.module, &resolved_elem, span, false)?;
                self.ensure_value_copyable(&resolved_elem, span)?;
                let tlen = self.check_expr(len)?;
                if tlen.ty != Type::Int {
                    return Err(self.err(
                        "E0301",
                        len.span,
                        format!("slice length must be 'int', found '{}'", tlen.ty),
                    ));
                }
                Ok(TExpr {
                    kind: TExprKind::MakeSlice {
                        elem_ty: resolved_elem.clone(),
                        len: Box::new(tlen),
                        check_non_neg: false,
                        arena_slot: None,
                    },
                    ty: Type::Slice(Box::new(resolved_elem)),
                    span,
                })
            }
            ExprKind::ArrayLit { elems } => self.check_array(elems, None, span),
            ExprKind::NewStruct { module: mod_alias, name, fields, is_heap, .. } => {
                self.check_generic_struct(expr, None)?;
                if *is_heap {
                    self.check_new_struct(mod_alias, name, fields, span)
                } else {
                    self.check_value_struct(mod_alias, name, fields, span)
                }
            }
            ExprKind::CallValue { callee, args } => {
                let tcallee = self.check_expr(callee)?;
                match tcallee.ty.clone() {
                    Type::Fn { params, ret } => {
                        self.check_indirect_call(tcallee, &params, &ret, args, span)
                    }
                    other => Err(self.err(
                        "E0301",
                        callee.span,
                        format!("expression of type '{}' is not callable", other),
                    )
                    .with_hint("only function values `fn(...) -> ...` can be called indirectly")),
                }
            }
            ExprKind::Move(inner) => {
                let tinner = self.check_expr(inner)?;
                if self.in_contract {
                    return Err(self
                        .err("E0321", span, "'move' cannot be used in a contract")
                        .with_hint("a contract only reads its values: remove 'move'"));
                }
                match tinner.kind {
                    TExprKind::LoadLocal(slot) => Ok(TExpr {
                        kind: TExprKind::Move { slot },
                        ty: tinner.ty,
                        span,
                    }),
                    TExprKind::FieldLoad { ref base, offset, .. } if self.is_owned_field(&base.ty, offset) => {
                        Ok(TExpr::take_field(tinner, span))
                    }
                    _ => Err(self
                        .err("E0321", inner.span, "'move' can only be applied to a local variable or an owned field")
                        .with_hint("bind the value to a variable first or pass it directly")),
                }
            }
            ExprKind::FormatStr { parts } => self.check_format_str(parts, span),
            ExprKind::Value(stmt) => self.check_value(stmt, None, span),
            ExprKind::Try(inner) => self.check_try(inner, span),
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } => self.check_any_call(expr, None),
        }
    }

    fn check_any_call(&mut self, expr: &Expr, expected: Option<&Type>) -> Result<TExpr, CompileError> {
        if let Some(value) = self.check_generic(expr, expected)? {
            return Ok(value);
        }
        match &expr.kind {
            ExprKind::Call { module, name, args, .. } => self.check_call(module, name, args, expr.span),
            ExprKind::MethodCall { base, name, args, .. } => self.check_method_call(base, name, args, expr.span),
            _ => unreachable!("not a call"),
        }
    }

    pub(super) fn check_expr_expected(
        &mut self,
        expr: &Expr,
        expected: Option<&Type>,
    ) -> Result<TExpr, CompileError> {
        match (&expr.kind, expected) {
            (ExprKind::NewStruct { .. }, Some(_)) => self.check_generic_struct(expr, expected)?,
            (ExprKind::Value(stmt), _) => return self.check_value(stmt, expected, expr.span),
            (ExprKind::ArrayLit { elems }, Some(Type::Slice(elem))) => {
                return self.check_array(elems, Some(elem), expr.span);
            }
            _ => {}
        }
        if let Some(expected_ty @ Type::Enum(key, _)) = expected {
            if let Some(edef) = self.find_enum_def_by_key(key).cloned() {
                if edef.is_data {
                    if let Some((ename, variant, args, shape_span)) =
                        self.data_enum_ctor_shape(expr, &edef)?
                    {
                        if ename == edef.display_name {
                            if args.len() > 1 {
                                return Err(self.err(
                                    "E0318", shape_span,
                                    format!("variant '{ename}.{variant}' accepts at most one payload argument, got {}", args.len()),
                                ));
                            }
                            return self.build_data_enum_ctor(
                                &edef,
                                expected_ty.clone(),
                                &variant,
                                args.first(),
                                shape_span,
                            );
                        } else if self.find_data_enum_by_display(&ename).is_some() {
                            return Err(self.err(
                                "E0301",
                                expr.span,
                                format!(
                                    "enum constructor '{}' cannot initialize '{}'",
                                    ename, edef.display_name
                                ),
                            ));
                        }
                    }
                }
            }
        }
        let mut value = match &expr.kind {
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } => self.check_any_call(expr, expected)?,
            _ => self.check_expr(expr)?,
        };
        if let Some(want) = expected {
            self.fit_literal(&mut value, want)?;
        }
        Ok(value)
    }

    /// `[a, b, c]`. The first element gives the type if the context does not.
    fn check_array(&mut self, elems: &[Expr], expected: Option<&Type>, span: Span) -> Result<TExpr, CompileError> {
        if elems.is_empty() && expected.is_none() {
            return Err(self
                .err("E0301", span, "cannot infer element type of empty array literal '[]'")
                .with_hint("use `make int[0]` to create an empty typed slice"));
        }
        let mut elem_ty = expected.cloned();
        let mut telems = Vec::with_capacity(elems.len());
        for e in elems {
            let mut te = self.check_expr_expected(e, elem_ty.as_ref())?;
            let ty = elem_ty.get_or_insert_with(|| te.ty.clone());
            if *ty == Type::Void || *ty == Type::Null {
                return Err(self.err("E0301", e.span, "invalid array element type"));
            }
            if !self.types_compatible(ty, &te.ty) {
                let err = self.err(
                    "E0301",
                    e.span,
                    format!("array literal element expects '{ty}', found '{}'", te.ty),
                );
                return Err(match self.mismatch_hint(ty, &te.ty) {
                    Some(hint) => err.with_hint(hint),
                    None => err,
                });
            }
            if te.ty == Type::Null {
                te.ty = ty.clone();
            }
            telems.push(te);
        }
        let elem_ty = elem_ty.expect("an element or the context gave it");
        self.ensure_value_copyable(&elem_ty, span)?;
        Ok(TExpr {
            kind: TExprKind::ArrayLit { elem_ty: elem_ty.clone(), elems: telems, arena_slot: None },
            ty: Type::Slice(Box::new(elem_ty)),
            span,
        })
    }

    // A qualified name must refer to the expected declaration's module.
    // Unqualified names still use contextual generic inference.
    pub(super) fn data_enum_base(
        &self,
        base: &Expr,
        expected: &EnumDef,
    ) -> Result<Option<String>, CompileError> {
        match &base.kind {
            ExprKind::Var(ident) if self.lookup_var(ident).is_none() => Ok(Some(ident.clone())),
            ExprKind::FieldAccess { base: module, field } => {
                let ExprKind::Var(alias) = &module.kind else { return Ok(None) };
                if self.lookup_var(alias).is_some() {
                    return Ok(None);
                }
                let Some(id) = self.module.imports.get(alias) else { return Ok(None) };
                if *field == expected.display_name
                    && !expected.canonical_key.starts_with(&format!("m{id}::"))
                {
                    return Err(self.err(
                        "E0301", base.span,
                        format!("enum '{alias}.{field}' belongs to a different module than the expected enum"),
                    ));
                }
                Ok(Some(field.clone()))
            }
            _ => Ok(None),
        }
    }

    fn data_enum_ctor_shape<'e>(
        &self,
        expr: &'e Expr,
        expected: &EnumDef,
    ) -> Result<Option<(String, String, &'e [Expr], Span)>, CompileError> {
        let (base, variant, args) = match &expr.kind {
            ExprKind::FieldAccess { base, field } => (base, field, &[][..]),
            ExprKind::MethodCall { base, name, args, .. } => (base, name, args.as_slice()),
            _ => return Ok(None),
        };
        Ok(self.data_enum_base(base, expected)?
            .map(|name| (name, variant.clone(), args, expr.span)))
    }

    fn build_data_enum_ctor(
        &mut self,
        edef: &EnumDef,
        expected_ty: Type,
        variant: &str,
        payload_arg: Option<&Expr>,
        span: Span,
    ) -> Result<TExpr, CompileError> {
        let Some(idx) = edef.variants.iter().position(|(n, _)| n == variant) else {
            let avail: Vec<&str> = edef.variants.iter().map(|(n, _)| n.as_str()).collect();
            return Err(self.err(
                "E0313",
                span,
                format!("enum '{}' has no variant '{}'", edef.display_name, variant),
            )
            .with_hint(format!("available variants: {}", avail.join(", "))));
        };
        let tag = edef.variants[idx].1;
        let payload_ty = edef.payloads.get(idx).cloned().flatten();
        let mut field_inits = vec![(
            0usize,
            Type::Int,
            TExpr {
                kind: TExprKind::IntLit(tag),
                ty: Type::Int,
                span,
            },
        )];
        match (payload_ty, payload_arg) {
            (Some(pty), Some(arg)) => {
                let mut ta = self.check_expr_expected(arg, Some(&pty))?;
                if !self.types_compatible(&pty, &ta.ty) {
                    let mut err = self.err(
                        "E0301",
                        arg.span,
                        format!(
                            "variant '{}.{}' expects payload '{}', found '{}'",
                            edef.display_name, variant, pty, ta.ty
                        ),
                    );
                    if let Some(h) = self.mismatch_hint(&pty, &ta.ty) {
                        err = err.with_hint(h);
                    }
                    return Err(err);
                }
                if ta.ty == Type::Null {
                    ta.ty = pty.clone();
                }
                field_inits.push((8, pty, ta));
            }
            (Some(_), None) => {
                return Err(self.err(
                    "E0318",
                    span,
                    format!(
                        "variant '{}.{}' requires a payload argument",
                        edef.display_name, variant
                    ),
                ));
            }
            (None, Some(arg)) => {
                return Err(self.err(
                    "E0318",
                    arg.span,
                    format!(
                        "variant '{}.{}' does not take a payload",
                        edef.display_name, variant
                    ),
                ));
            }
            (None, None) => {}
        }
        let size_bytes = self
            .struct_layouts
            .get(&edef.canonical_key)
            .map(|l| l.size_bytes)
            .unwrap_or(16);
        Ok(TExpr {
            kind: TExprKind::NewStruct {
                struct_key: edef.canonical_key.clone(),
                size_bytes,
                field_inits,
                arena_slot: None,
            },
            ty: expected_ty,
            span,
        })
    }

    fn local_helper_call(
        &self,
        helper_name: &str,
        args: Vec<TExpr>,
        ret_ty: Type,
        span: Span,
    ) -> Result<TExpr, CompileError> {
        let Some(sig) = self.sigs[self.module.id].get(helper_name) else {
            return Err(self.err(
                "E0317",
                span,
                format!("internal helper '{}' is unavailable", helper_name),
            ));
        };
        Ok(TExpr {
            kind: TExprKind::Call {
                target_sym: sig.sym_name.clone(),
                callee_key: sig.key.clone(),
                args,
                ret_is_i32: sig.ret_is_i32,
                runtime_requires: Vec::new(),
            },
            ty: ret_ty,
            span,
        })
    }

    fn check_supported_key_type(&self, ty: &Type, span: Span) -> Result<(), CompileError> {
        match ty {
            Type::Int | Type::U8 | Type::Bool | Type::Str => Ok(()),
            Type::Enum(key, name) => {
                if self
                    .find_enum_def_by_key(key)
                    .map(|e| e.is_data)
                    .unwrap_or(false)
                {
                    return Err(self
                        .err(
                            "E0301",
                            span,
                            format!("data enum '{}' cannot be used as a Map/Set key", name),
                        )
                        .with_hint("only int, u8, bool, ordinary enums, and str keys are supported"));
                }
                Ok(())
            }
            other => Err(self
                .err(
                    "E0301",
                    span,
                    format!("unsupported Map/Set key type '{}'", other),
                )
                .with_hint("supported key types: int, u8, bool, str, ordinary enum (float keys are rejected)")),
        }
    }

    /// Whether a plain copy of the value would be freed a second time.
    fn has_one_owner(&self, ty: &Type) -> bool {
        match ty {
            Type::Pointer(_) | Type::Slice(_) => true,
            Type::Enum(key, _) => self.struct_layouts.get(key).is_some_and(|l| l.is_data_enum && !l.is_copyable),
            _ => false,
        }
    }

    fn check_map_intrinsic(
        &mut self,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        match name {
            "__qed_hash" => {
                if args.len() != 1 {
                    return Err(self.err("E0318", span, "__qed_hash expects 1 argument"));
                }
                let ta = self.check_expr(&args[0])?;
                self.check_supported_key_type(&ta.ty, args[0].span)?;
                let key_ty = ta.ty.clone();
                if key_ty == Type::Str {
                    self.local_helper_call("hash_str_key", vec![ta], Type::Int, span)
                } else {
                    let as_int = if key_ty == Type::Int {
                        ta
                    } else {
                        TExpr {
                            kind: TExprKind::Cast {
                                expr: Box::new(ta),
                                from_ty: key_ty,
                                to_ty: Type::Int,
                            },
                            ty: Type::Int,
                            span,
                        }
                    };
                    self.local_helper_call("hash_int_key", vec![as_int], Type::Int, span)
                }
            }
            "__qed_eq" => {
                if args.len() != 2 {
                    return Err(self.err("E0318", span, "__qed_eq expects 2 arguments"));
                }
                let a = self.check_expr(&args[0])?;
                let b = self.check_expr_expected(&args[1], Some(&a.ty))?;
                self.check_supported_key_type(&a.ty, args[0].span)?;
                if a.ty != b.ty {
                    return Err(self.err(
                        "E0301",
                        args[1].span,
                        format!("key equality requires matching types, found '{}' and '{}'", a.ty, b.ty),
                    ));
                }
                if a.ty == Type::Str {
                    self.local_helper_call("keys_equal_str", vec![a, b], Type::Bool, span)
                } else {
                    Ok(TExpr {
                        kind: TExprKind::Binary {
                            op: BinOp::Eq,
                            lhs: Box::new(a),
                            rhs: Box::new(b),
                            check_div_zero: false,
                        },
                        ty: Type::Bool,
                        span,
                    })
                }
            }
            "__qed_clone" => {
                if args.len() != 1 {
                    return Err(self.err("E0318", span, "__qed_clone expects 1 argument"));
                }
                let a = self.check_expr(&args[0])?;
                match &a.ty {
                    Type::Str => self.local_helper_call("clone_str_val", vec![a], Type::Str, span),
                    // A method returns the element itself, and the memory pass
                    // checks that this borrow ends before its container
                    // changes. A function that fills a second container with
                    // elements would give each of them two owners.
                    ty if self.has_one_owner(ty) && self.lookup_var("self").is_none() => Err(self
                        .err("E0406", span, format!("'{ty}' has one owner and cannot be copied out of a container"))
                        .with_hint("borrow the elements one by one instead")),
                    _ => Ok(a),
                }
            }
            // Byte arithmetic on raw pointers for the libc calls inside std.
            // Every backend keeps pointers as 64-bit integers, so casts are enough.
            "__qed_offset" | "__qed_address" => {
                let want = if name == "__qed_offset" { 2 } else { 1 };
                if args.len() != want {
                    return Err(self.err("E0318", span, format!("{name} expects {want} argument(s)")));
                }
                let p = self.check_expr(&args[0])?;
                if !matches!(p.ty, Type::Ptr | Type::Str | Type::Pointer(_)) {
                    return Err(self.err("E0301", span, format!("{name} expects a pointer")));
                }
                let cast = |e: TExpr, to: Type| TExpr {
                    ty: to.clone(),
                    kind: TExprKind::Cast { from_ty: e.ty.clone(), to_ty: to, expr: Box::new(e) },
                    span,
                };
                let address = cast(p, Type::Int);
                if want == 1 {
                    return Ok(address);
                }
                let n = self.check_expr(&args[1])?;
                if n.ty != Type::Int {
                    return Err(self.err("E0301", span, "__qed_offset expects an int byte count"));
                }
                let sum = TExprKind::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(address),
                    rhs: Box::new(n),
                    check_div_zero: false,
                };
                Ok(cast(TExpr { kind: sum, ty: Type::Int, span }, Type::Ptr))
            }
            _ => unreachable!(),
        }
    }

    fn make_fn_ref(
        &self,
        target_mod: usize,
        name: &str,
        span: Span,
    ) -> Result<Option<TExpr>, CompileError> {
        let Some(sig) = self.sigs.get(target_mod).and_then(|m| m.get(name)) else {
            return Ok(None);
        };
        if sig.param_owned.iter().any(|b| *b)
            || sig.param_inferred_consumed.iter().any(|b| *b)
        {
            return Err(self
                .err(
                    "E0301",
                    span,
                    format!(
                        "function '{}' has a consuming `own` parameter and cannot be used as a plain function value",
                        sig.display_name
                    ),
                )
                .with_hint("wrap it in a small non-owning function or call it directly"));
        }
        if sig.variadic {
            return Err(self
                .err("E0301", span, format!("variadic function '{}' cannot be used as a function value", sig.display_name))
                .with_hint("wrap it in a function with fixed parameters"));
        }
        if sig.has_contracts {
            return Err(self
                .err(
                    "E0402",
                    span,
                    format!(
                        "function '{}' has requires/ensures contracts that a plain function value cannot express",
                        sig.display_name
                    ),
                )
                .with_hint("call the function directly or wrap it without contracts"));
        }
        let mut params = Vec::with_capacity(sig.params.len());
        for (_, pty) in &sig.params {
            let p = as_value(pty);
            if matches!(p, Type::Void | Type::Null)
                || p.is_value_aggregate(self.struct_layouts)
            {
                return Err(self.err(
                    "E0301",
                    span,
                    format!(
                        "function '{}' cannot be used as a function value: unsupported parameter ABI '{}'",
                        sig.display_name, p
                    ),
                ));
            }
            params.push(p);
        }
        let ret = sig.return_type.clone();
        if ret != Type::Void && ret.is_value_aggregate(self.struct_layouts) {
            return Err(self.err(
                "E0301",
                span,
                format!(
                    "function '{}' cannot be used as a function value: unsupported aggregate return '{}'",
                    sig.display_name, ret
                ),
            ));
        }
        let ty = Type::Fn {
            params,
            ret: Box::new(ret),
        };
        Ok(Some(TExpr {
            kind: TExprKind::FuncRef {
                target_sym: sig.sym_name.clone(),
            },
            ty,
            span,
        }))
    }

    fn check_indirect_call(
        &mut self,
        callee: TExpr,
        params: &[Type],
        ret: &Type,
        args: &[Expr],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        if args.len() != params.len() {
            return Err(self.err(
                "E0318",
                span,
                format!(
                    "function value expects {} argument(s), got {}",
                    params.len(),
                    args.len()
                ),
            ));
        }
        let mut targs = Vec::with_capacity(args.len());
        for (i, (a, expected)) in args.iter().zip(params.iter()).enumerate() {
            let mut ta = self.check_expr_expected(a, Some(expected))?;
            if !self.types_compatible(expected, &ta.ty) {
                return Err(self.err(
                    "E0301",
                    a.span,
                    format!(
                        "argument {} of function value expects '{}', found '{}'",
                        i + 1,
                        expected,
                        ta.ty
                    ),
                ));
            }
            if ta.ty == Type::Null {
                ta.ty = expected.clone();
            }
            targs.push(ta);
        }
        Ok(TExpr {
            kind: TExprKind::CallIndirect {
                callee: Box::new(callee),
                args: targs,
            },
            ty: ret.clone(),
            span,
        })
    }

    fn check_field_or_const_or_enum(
        &mut self,
        base: &Expr,
        field: &str,
        span: Span,
    ) -> Result<TExpr, CompileError> {
        // 1. Enum variant in local or selectively imported module: `EnumName.Variant`
        if let ExprKind::Var(ident) = &base.kind {
            if self.lookup_var(ident).is_none() {
                if let Some(edef) = self.enums.get(&(self.module.id, ident.clone())).cloned() {
                    return self.resolve_enum_variant(edef, field, span);
                }
                if let Some(&(target_mod, _)) = self.module.imported_symbols.get(ident) {
                    if let Some(edef) = self.enums.get(&(target_mod, ident.clone())).cloned() {
                        return self.resolve_enum_variant(edef, field, span);
                    }
                }
                // 2. Imported module constant or function reference: `mod.CONST_NAME` / `mod.fn`
                if let Some(&target_mod) = self.module.imports.get(ident) {
                    if let Some(cv) = self.consts.get(&(target_mod, field.to_string())) {
                        return Ok(self.const_val_to_expr(cv, span));
                    }
                    if let Some(te) = self.make_fn_ref(target_mod, field, span)? {
                        return Ok(te);
                    }
                    return Err(self.err(
                        "E0309",
                        span,
                        format!("module '{}' has no constant '{}'", ident, field),
                    ));
                }
            }
        }

        // 3. Imported module enum variant: `mod.EnumName.Variant`
        if let ExprKind::FieldAccess { base: mod_base, field: enum_name } = &base.kind {
            if let ExprKind::Var(mod_alias) = &mod_base.kind {
                if self.lookup_var(mod_alias).is_none() {
                    if let Some(&target_mod) = self.module.imports.get(mod_alias) {
                        if let Some(edef) = self.enums.get(&(target_mod, enum_name.clone())).cloned() {
                            return self.resolve_enum_variant(edef, field, span);
                        }
                    }
                }
            }
        }

        // 3b. Data enum constructor without an expected type: ask for annotation.
        if let ExprKind::Var(ident) = &base.kind {
            if self.lookup_var(ident).is_none() && self.find_data_enum_by_display(ident).is_some() {
                return Err(self
                    .err(
                        "E0301",
                        span,
                        format!(
                            "cannot infer the concrete enum type for constructor '{}.{}'",
                            ident, field
                        ),
                    )
                    .with_hint(format!(
                        "add a type annotation such as `let x: {0}<...> = ...`",
                        ident
                    )));
            }
        }

        // 4. Slice properties (`arr.len`, `arr.ptr`) and String property (`s.len`)
        let tbase = self.check_expr(base)?;
        if tbase.ty == Type::Str && field == "len" {
            return Ok(TExpr {
                kind: TExprKind::StrLen {
                    expr: Box::new(tbase),
                },
                ty: Type::Int,
                span,
            });
        }
        if let Type::Slice(inner) = tbase.ty.clone() {
            return match field {
                "len" => Ok(TExpr {
                    kind: TExprKind::SliceLen { slice: Box::new(tbase) },
                    ty: Type::Int,
                    span,
                }),
                "ptr" => Ok(TExpr {
                    kind: TExprKind::SlicePtr { slice: Box::new(tbase) },
                    ty: Type::Pointer(inner),
                    span,
                }),
                _ => Err(self
                    .err(
                        "E0313",
                        span,
                        format!("slice '{}' has no property '{}'", tbase.ty, field),
                    )
                    .with_hint("available slice properties: len, ptr")),
            };
        }

        // 5. Struct field access
        let (offset, field_ty) = self.lookup_struct_field(&tbase.ty, field, span)?;
        Ok(TExpr {
            kind: TExprKind::FieldLoad {
                base: Box::new(tbase),
                offset,
                field_ty: field_ty.clone(),
            },
            ty: field_ty,
            span,
        })
    }

    fn resolve_enum_variant(
        &mut self,
        edef: EnumDef,
        variant: &str,
        span: Span,
    ) -> Result<TExpr, CompileError> {
        if edef.is_data {
            let ty = Type::Enum(edef.canonical_key.clone(), edef.display_name.clone());
            return self.build_data_enum_ctor(&edef, ty, variant, None, span);
        }
        for (vname, val) in &edef.variants {
            if vname == variant {
                return Ok(TExpr {
                    kind: TExprKind::IntLit(*val),
                    ty: Type::Enum(edef.canonical_key.clone(), edef.display_name.clone()),
                    span,
                });
            }
        }
        let avail: Vec<&str> = edef.variants.iter().map(|(n, _)| n.as_str()).collect();
        Err(self
            .err(
                "E0313",
                span,
                format!("enum '{}' has no variant '{}'", edef.display_name, variant),
            )
            .with_hint(format!("available variants: {}", avail.join(", "))))
    }

    fn check_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
    ) -> Result<TExpr, CompileError> {
        let mut tlhs = self.check_expr(lhs)?;
        let mut trhs = self.check_expr(rhs)?;
        self.fit_operands(&mut tlhs, &mut trhs)?;
        if op == BinOp::Add && tlhs.ty == Type::Str && trhs.ty == Type::Str {
            return Ok(TExpr {
                kind: TExprKind::StrBuild {
                    parts: vec![tlhs, trhs],
                    specs: Vec::new(),
                    arena_slot: None,
                },
                ty: Type::Str,
                span,
            });
        }
        let ty = match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                if !tlhs.ty.is_numeric() || tlhs.ty != trhs.ty {
                    let mut err = self.err(
                        "E0301",
                        span,
                        format!(
                            "arithmetic operator requires matching numeric operands, found '{}' and '{}'",
                            tlhs.ty, trhs.ty
                        ),
                    );
                    if let Some(h) = self.mismatch_hint(&tlhs.ty, &trhs.ty) {
                        err = err.with_hint(h);
                    }
                    return Err(err);
                }
                tlhs.ty.clone()
            }
            BinOp::Mod
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr => {
                if !tlhs.ty.is_integer() || tlhs.ty != trhs.ty {
                    let mut err = self.err(
                        "E0301",
                        span,
                        format!(
                            "integer/bitwise operator requires matching 'int' or 'u8' operands, found '{}' and '{}'",
                            tlhs.ty, trhs.ty
                        ),
                    );
                    if let Some(h) = self.mismatch_hint(&tlhs.ty, &trhs.ty) {
                        err = err.with_hint(h);
                    }
                    return Err(err);
                }
                tlhs.ty.clone()
            }
            BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte => {
                if !tlhs.ty.is_numeric() || tlhs.ty != trhs.ty {
                    let mut err = self.err(
                        "E0301",
                        span,
                        format!(
                            "comparison requires matching numeric operands, found '{}' and '{}'",
                            tlhs.ty, trhs.ty
                        ),
                    );
                    if let Some(h) = self.mismatch_hint(&tlhs.ty, &trhs.ty) {
                        err = err.with_hint(h);
                    }
                    return Err(err);
                }
                Type::Bool
            }
            BinOp::Eq | BinOp::Neq => {
                let ok = (tlhs.ty == trhs.ty && tlhs.ty != Type::Void)
                    || (tlhs.ty.is_pointer_like() && trhs.ty.is_pointer_like())
                    || (tlhs.ty == Type::Str && trhs.ty == Type::Null)
                    || (tlhs.ty == Type::Null && trhs.ty == Type::Str);
                if !ok {
                    let err = self.err("E0301", span, format!("cannot compare '{}' and '{}'", tlhs.ty, trhs.ty));
                    return Err(match self.mismatch_hint(&tlhs.ty, &trhs.ty) {
                        Some(hint) => err.with_hint(hint),
                        None => err,
                    });
                }
                Type::Bool
            }
            BinOp::And | BinOp::Or => {
                if tlhs.ty != Type::Bool || trhs.ty != Type::Bool {
                    return Err(self.err(
                        "E0301",
                        span,
                        format!(
                            "logical operator requires 'bool' operands, found '{}' and '{}'",
                            tlhs.ty, trhs.ty
                        ),
                    ));
                }
                Type::Bool
            }
        };
        Ok(TExpr {
            kind: TExprKind::Binary {
                op,
                lhs: Box::new(tlhs),
                rhs: Box::new(trhs),
                check_div_zero: false,
            },
            ty,
            span,
        })
    }

    fn resolve_struct_init(
        &mut self,
        mod_alias: &Option<String>,
        name: &str,
        fields: &[(String, Expr, Span)],
        span: Span,
    ) -> Result<(usize, String, StructLayout, Vec<(usize, Type, TExpr)>), CompileError> {
        let mut target_mod = match mod_alias {
            None => self.module.id,
            Some(alias) => {
                if let Some(id) = alias.strip_prefix("__m").and_then(|s| s.parse::<usize>().ok()) {
                    id
                } else {
                    *self.module.imports.get(alias).ok_or_else(|| {
                        self.err("E0307", span, format!("unknown imported module '{}'", alias))
                    })?
                }
            }
        };
        let mut key = canonical_struct_key(target_mod, name);
        if mod_alias.is_none() && !self.struct_layouts.contains_key(&key) {
            if let Some(&(imp_mod, _)) = self.module.imported_symbols.get(name) {
                target_mod = imp_mod;
                key = canonical_struct_key(target_mod, name);
            }
        }
        let Some(layout) = self.struct_layouts.get(&key).cloned() else {
            return Err(self.err("E0307", span, format!("unknown struct '{}'", name)));
        };

        let mut seen: HashMap<String, ()> = HashMap::new();
        let mut field_inits: Vec<(usize, Type, TExpr)> = Vec::new();
        for (fname, fexpr, fspan) in fields {
            let Some((_, expected_ty, offset)) = layout.fields.iter().find(|(n, _, _)| n == fname)
            else {
                return Err(self.err(
                    "E0313",
                    *fspan,
                    format!("struct '{}' has no field '{}'", layout.display_name, fname),
                ));
            };
            if seen.insert(fname.clone(), ()).is_some() {
                return Err(self.err(
                    "E0313",
                    *fspan,
                    format!("duplicate field '{}' in struct initializer", fname),
                ));
            }
            let mut_te_expected = expected_ty.clone();
            let mut te = self.check_expr_expected(fexpr, Some(&mut_te_expected))?;
            if !self.types_compatible(expected_ty, &te.ty) {
                let mut err = self.err(
                    "E0301",
                    fexpr.span,
                    format!(
                        "field '{}' of '{}' expects '{}', found '{}'",
                        fname, layout.display_name, expected_ty, te.ty
                    ),
                );
                if let Some(h) = self.mismatch_hint(expected_ty, &te.ty) {
                    err = err.with_hint(h);
                }
                return Err(err);
            }
            if te.ty == Type::Null {
                te.ty = expected_ty.clone();
            }
            field_inits.push((*offset, expected_ty.clone(), te));
        }
        for (fname, _, _) in &layout.fields {
            if !seen.contains_key(fname) {
                return Err(self.err(
                    "E0313",
                    span,
                    format!(
                        "missing field '{}' in initializer for struct '{}'",
                        fname, layout.display_name
                    ),
                ));
            }
        }
        Ok((
            target_mod,
            key,
            layout,
            field_inits,
        ))
    }

    fn check_new_struct(
        &mut self,
        mod_alias: &Option<String>,
        name: &str,
        fields: &[(String, Expr, Span)],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        let (target_mod, key, layout, field_inits) =
            self.resolve_struct_init(mod_alias, name, fields, span)?;
        Ok(TExpr {
            kind: TExprKind::NewStruct {
                struct_key: key,
                size_bytes: layout.size_bytes,
                field_inits,
                arena_slot: None,
            },
            ty: Type::Pointer(Box::new(Type::Struct(
                Some(format!("m{}", target_mod)),
                name.to_string(),
            ))),
            span,
        })
    }

    fn check_value_struct(
        &mut self,
        mod_alias: &Option<String>,
        name: &str,
        fields: &[(String, Expr, Span)],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        let (target_mod, key, layout, field_inits) =
            self.resolve_struct_init(mod_alias, name, fields, span)?;
        let value_ty = Type::Struct(Some(format!("m{}", target_mod)), name.to_string());
        self.ensure_value_copyable(&value_ty, span)?;
        Ok(TExpr {
            kind: TExprKind::NewStruct {
                struct_key: key,
                size_bytes: layout.size_bytes,
                field_inits,
                arena_slot: None,
            },
            ty: value_ty,
            span,
        })
    }

    fn check_call(
        &mut self,
        module: &Option<String>,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        if module.is_none() {
            if let Some((slot, vty)) = self.lookup_var(name) {
                if let Type::Fn { params, ret } = vty {
                    let callee = TExpr {
                        kind: TExprKind::LoadLocal(slot),
                        ty: Type::Fn {
                            params: params.clone(),
                            ret: ret.clone(),
                        },
                        span,
                    };
                    return self.check_indirect_call(callee, &params, &ret, args, span);
                }
                return Err(self.err(
                    "E0301",
                    span,
                    format!("value '{}' of type '{}' is not callable", name, vty),
                ));
            }
        }
        if module.is_none()
            && matches!(name, "__qed_hash" | "__qed_eq" | "__qed_clone" | "__qed_offset" | "__qed_address")
        {
            return self.check_map_intrinsic(name, args, span);
        }
        if let Some((newline, stderr)) = self.print_builtin(name).filter(|_| module.is_none()) {
            return self.check_print(newline, stderr, args, span);
        }

        if module.is_none() && name == "free" {
            if args.len() != 1 {
                return Err(self.err("E0316", span, "'free' expects exactly 1 argument"));
            }
            let ta = self.check_expr(&args[0])?;
            let is_slice = matches!(ta.ty, Type::Slice(_));
            if !ta.ty.is_pointer_like() && !is_slice {
                return Err(self.err(
                    "E0316",
                    args[0].span,
                    format!("'free' requires a pointer or slice type, found '{}'", ta.ty),
                ));
            }
            return Ok(TExpr {
                kind: TExprKind::BuiltinFree {
                    ptr_expr: Box::new(ta),
                    is_slice,
                },
                ty: Type::Void,
                span,
            });
        }

        let target_mod_id = match module {
            None => {
                if self.sigs[self.module.id].contains_key(name) {
                    self.module.id
                } else if let Some(&(imp_mod, _)) = self.module.imported_symbols.get(name) {
                    imp_mod
                } else {
                    self.module.id
                }
            }
            Some(alias) => {
                if let Some(id) = alias.strip_prefix("__m").and_then(|s| s.parse::<usize>().ok()) {
                    id
                } else {
                    *self.module.imports.get(alias).ok_or_else(|| {
                        self.err("E0307", span, format!("unknown imported module '{}'", alias))
                    })?
                }
            }
        };

        let Some(sig) = self.sigs[target_mod_id].get(name) else {
            let label = match module {
                Some(m) => format!("{}.{}", m, name),
                None => name.to_string(),
            };
            return Err(self.err("E0317", span, format!("undefined function '{}'", label)));
        };

        if args.len() < sig.params.len() || args.len() > sig.params.len() && !sig.variadic {
            return Err(self.err(
                "E0318",
                span,
                format!(
                    "function '{}' expects {}{} argument(s), got {}",
                    name,
                    if sig.variadic { "at least " } else { "" },
                    sig.params.len(),
                    args.len()
                ),
            ));
        }

        let mut targs = Vec::with_capacity(args.len());
        for (i, (a, (_, expected_raw))) in args.iter().zip(sig.params.iter()).enumerate() {
            let expected = as_value(expected_raw);
            let mut ta = self.check_expr_expected(a, Some(&expected))?;
            let no_callback = sig.is_extern && ta.ty == Type::Null && matches!(expected, Type::Fn { .. });
            if !no_callback && !self.types_compatible(&expected, &ta.ty) {
                let mut err = self.err(
                    "E0301",
                    a.span,
                    format!(
                        "argument {} of '{}' expects '{}', found '{}'",
                        i + 1,
                        name,
                        expected,
                        ta.ty
                    ),
                );
                if let Some(h) = self.mismatch_hint(&expected, &ta.ty) {
                    err = err.with_hint(h);
                }
                return Err(err);
            }
            if sig.is_extern {
                self.check_callback(expected_raw, &ta)?;
            }
            if ta.ty == Type::Null {
                ta.ty = expected;
            }
            targs.push(ta);
        }
        if args.len() > 100 {
            return Err(self.err("E0306", span, format!("'{name}' cannot take more than 100 arguments")));
        }
        for a in &args[sig.params.len()..] {
            targs.push(self.check_variadic_arg(a)?);
        }

        Ok(TExpr {
            kind: TExprKind::Call {
                target_sym: sig.sym_name.clone(),
                callee_key: sig.key.clone(),
                args: targs,
                ret_is_i32: sig.ret_is_i32,
                runtime_requires: Vec::new(),
            },
            ty: sig.return_type.clone(),
            span,
        })
    }

    fn check_method_call(
        &mut self,
        base: &Expr,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        if let ExprKind::Var(ident) = &base.kind {
            if self.lookup_var(ident).is_none()
                && self.find_data_enum_by_display(ident).is_some()
                && !self.module.imports.contains_key(ident)
            {
                return Err(self
                    .err(
                        "E0301",
                        span,
                        format!(
                            "cannot infer the concrete enum type for constructor '{}.{}'",
                            ident, name
                        ),
                    )
                    .with_hint(format!(
                        "add a type annotation such as `let x: {0}<...> = ...`",
                        ident
                    )));
            }
        }
        // 1. Imported module call: `mod.func(args...)`
        if let ExprKind::Var(alias) = &base.kind {
            if self.lookup_var(alias).is_none() && self.module.imports.contains_key(alias) {
                return self.check_call(&Some(alias.clone()), name, args, span);
            }
        }

        // 2. Struct method call: `receiver.method(args...)` -> `__impl_Struct__method(receiver, args...)`
        let tbase = self.check_expr(base)?;
        let (target_mod_id, struct_name) = match &tbase.ty {
            Type::Pointer(inner) => match inner.as_ref() {
                Type::Struct(Some(m_str), sname) => {
                    let mid = m_str
                        .strip_prefix('m')
                        .and_then(|s| s.parse::<usize>().ok())
                        .unwrap_or(self.module.id);
                    (mid, sname.clone())
                }
                _ => {
                    return Err(self.err(
                        "E0317",
                        span,
                        format!("type '{}' has no method '{}'", tbase.ty, name),
                    ));
                }
            },
            Type::Struct(Some(m_str), sname) => {
                let mid = m_str
                    .strip_prefix('m')
                    .and_then(|s| s.parse::<usize>().ok())
                    .unwrap_or(self.module.id);
                (mid, sname.clone())
            }
            other => {
                return Err(self.err(
                    "E0317",
                    span,
                    format!("type '{}' has no method '{}'", other, name),
                ));
            }
        };

        let impl_fn_name = format!("__impl_{}__{}", struct_name, name);
        let Some(sig) = self.sigs[target_mod_id].get(&impl_fn_name) else {
            // Fallback: calling a function-typed struct field, e.g. `h.f(2)`.
            let key = format!("m{}::{}", target_mod_id, struct_name);
            if let Some(layout) = self.struct_layouts.get(&key) {
                if let Some((_, fty, offset)) = layout.fields.iter().find(|(n, _, _)| n == name) {
                    if let Type::Fn { params, ret } = fty.clone() {
                        let callee = TExpr {
                            kind: TExprKind::FieldLoad {
                                base: Box::new(tbase),
                                offset: *offset,
                                field_ty: fty.clone(),
                            },
                            ty: fty.clone(),
                            span,
                        };
                        return self.check_indirect_call(callee, &params, &ret, args, span);
                    }
                }
            }
            return Err(self.err(
                "E0317",
                span,
                format!("struct '{}' has no method '{}'", struct_name, name),
            ));
        };

        let expected_user_args = sig.params.len().saturating_sub(1);
        if args.len() != expected_user_args {
            return Err(self.err(
                "E0318",
                span,
                format!(
                    "method '{}.{}' expects {} argument(s), got {}",
                    struct_name,
                    name,
                    expected_user_args,
                    args.len()
                ),
            ));
        }

        let mut targs = Vec::with_capacity(args.len() + 1);
        targs.push(tbase);
        for (i, (a, (_, expected_raw))) in args.iter().zip(sig.params.iter().skip(1)).enumerate() {
            let expected = if *expected_raw == Type::CInt32 {
                Type::Int
            } else {
                expected_raw.clone()
            };
            let mut ta = self.check_expr_expected(a, Some(&expected))?;
            if !self.types_compatible(&expected, &ta.ty) {
                let mut err = self.err(
                    "E0301",
                    a.span,
                    format!(
                        "argument {} of '{}.{}' expects '{}', found '{}'",
                        i + 1,
                        struct_name,
                        name,
                        expected,
                        ta.ty
                    ),
                );
                if let Some(h) = self.mismatch_hint(&expected, &ta.ty) {
                    err = err.with_hint(h);
                }
                return Err(err);
            }
            if ta.ty == Type::Null {
                ta.ty = expected;
            }
            targs.push(ta);
        }

        Ok(TExpr {
            kind: TExprKind::Call {
                target_sym: sig.sym_name.clone(),
                callee_key: sig.key.clone(),
                args: targs,
                ret_is_i32: sig.ret_is_i32,
                runtime_requires: Vec::new(),
            },
            ty: sig.return_type.clone(),
            span,
        })
    }
}
