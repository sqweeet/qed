use std::collections::HashMap;

use crate::diagnostics::{CompileError, Span};
use crate::sema::closures::closure_name;
use crate::sema::ir::*;
use crate::sema::types::{canonical_struct_key, resolve_type, validate_value_type};
use crate::syntax::ast::*;

use super::index::load;
use super::literal::{fold_u64, is_written, WRAPS};
use super::narrow;
use super::typecall::call;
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
                        let signed = matches!(tinner.ty.int_range(), Some((min, _)) if min < 0);
                        if !signed && !tinner.ty.is_float() {
                            return Err(self.err(
                                "E0301",
                                span,
                                format!("unary '-' requires a signed number, found '{}'", tinner.ty),
                            ));
                        }
                        Ok(narrow::unary(UnaryOp::Neg, tinner, span))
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
                                format!("unary '~' requires a whole number, found '{}'", tinner.ty),
                            ));
                        }
                        if let (TExprKind::IntLit(n), true) = (&tinner.kind, tinner.ty.is_u64()) {
                            return Ok(TExpr { kind: TExprKind::IntLit(!n), ty: tinner.ty, span });
                        }
                        Ok(narrow::unary(UnaryOp::BitNot, tinner, span))
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs } => self.check_binary(*op, lhs, rhs, span),
            // A decimal number that needs a `u64`.
            ExprKind::Cast { expr: inner, .. } if matches!(inner.kind, ExprKind::IntLit(_)) && is_written(expr, &self.module.source) => {
                let kind = self.check_expr(inner)?.kind;
                Ok(TExpr { kind, ty: Type::Narrow(Narrow::U64), span })
            }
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
                if tinner.ty == resolved && resolved.is_pointer_like() {
                    // Such a cast has a meaning of its own, see `dynamic.rs`.
                    return Ok(tinner);
                }
                let valid = tinner.ty == resolved
                    || (tinner.ty.is_numeric() && resolved.is_numeric())
                    || (tinner.ty == Type::Bool && resolved.is_integer())
                    || (matches!(tinner.ty, Type::Enum(_, _)) && resolved.is_integer())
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
                if resolved.is_numeric() && (tinner.ty.packed_bytes().is_some() || resolved.packed_bytes().is_some()) {
                    let value = match tinner.ty {
                        Type::Enum(..) => narrow::convert(tinner, &Type::Int),
                        _ => tinner,
                    };
                    return Ok(TExpr { span, ..narrow::convert(value, &resolved) });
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
            ExprKind::Index { base, index } => self.check_index(base, index, span),
            ExprKind::Range { base, start, end } => {
                self.check_range(base, start.as_deref(), end.as_deref(), span)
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
                self.ensure_by_value(&resolved_elem, span)?;
                if (resolved_elem.is_owning_struct(self.struct_layouts) || closure_name(&resolved_elem).is_some())
                    && !self.generics.is_instance(self.module.id, &self.function)
                {
                    return Err(self
                        .err("E0301", span, format!("nobody would free what the elements of this buffer own: '{resolved_elem}'"))
                        .with_hint(format!("write `make {resolved_elem}[n]`, or use a `*Vec<{resolved_elem}>`")));
                }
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
            ExprKind::MakeSlice { elem_ty, lens } => self.check_make(elem_ty, lens, span),
            ExprKind::ArrayLit { elems } => self.check_array(elems, None, span),
            ExprKind::NewStruct { module: mod_alias, name, fields, is_heap, .. } => {
                self.check_generic_struct(expr, None)?;
                self.note_captures(name, fields);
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
                    ty if closure_name(&ty).is_some() => self.call_closure(tcallee, args, span),
                    other => Err(self.err(
                        "E0301",
                        callee.span,
                        format!("expression of type '{}' is not callable", other),
                    )
                    .with_hint("only function values `fn(...) -> ...` can be called indirectly")),
                }
            }
            ExprKind::Move(inner) => self.check_move(inner, span),
            ExprKind::FormatStr { parts } => self.check_format_str(parts, span),
            ExprKind::Value(stmt) => self.check_value(stmt, None, span),
            ExprKind::Function { function, is_move } => {
                let own_name = self.naming.take();
                self.check_function_value(function, *is_move, own_name.as_deref(), span)
            }
            ExprKind::Try(inner) => self.check_try(inner, span),
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } => self.check_any_call(expr, None),
        }
    }

    fn check_any_call(&mut self, expr: &Expr, expected: Option<&Type>) -> Result<TExpr, CompileError> {
        if let Some(value) = self.check_generic(expr, expected)? {
            return Ok(value);
        }
        match &expr.kind {
            // Type arguments of other functions are gone: `mono` expanded them.
            ExprKind::Call { type_args, args, .. } if !type_args.is_empty() => self.size_of(type_args, args, expr.span),
            ExprKind::Call { module, name, args, .. } => self.check_call(module, name, args, expr.span),
            ExprKind::MethodCall { base, name, args, .. } => self.check_method_call(base, name, args, expr.span),
            _ => unreachable!("not a call"),
        }
    }

    /// `size_of<T>()`: the bytes of one element of a `T[]`, and what C calls
    /// `sizeof` for an `extern struct`.
    fn size_of(&self, types: &[Type], args: &[Expr], span: Span) -> Result<TExpr, CompileError> {
        let ([ty], []) = (types, args) else {
            return Err(self.err("E0318", span, "size_of expects one type and no arguments: `size_of<Vertex>()`"));
        };
        let ty = resolve_type(self.module, ty, span, self.struct_exists, self.enums, false)?;
        validate_value_type(self.module, &ty, span, false)?;
        let size = ty.size_bytes_with(self.struct_layouts) as i64;
        Ok(TExpr { kind: TExprKind::IntLit(size), ty: Type::Int, span })
    }

    pub(crate) fn check_expr_expected(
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
            (ExprKind::ArrayLit { elems }, Some(ty)) if self.array_layout(ty).is_some() => {
                return self.check_array_value(elems, ty, expr.span);
            }
            _ => {}
        }
        if let Some(expected_ty @ Type::Enum(key, _)) = expected {
            if let Some(edef) = self.find_enum_def_by_key(key).cloned() {
                if edef.is_data && !edef.is_interface {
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
            value = self.to_interface(value, want);
            value = self.fit_closure(value, want);
        }
        Ok(value)
    }

    /// `[a, b, c]`. The first element gives the type if the context does not.
    pub(super) fn check_array(&mut self, elems: &[Expr], expected: Option<&Type>, span: Span) -> Result<TExpr, CompileError> {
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
        self.ensure_by_value(&elem_ty, span)?;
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
            // The compiler matches on an interface, where a parameter may have its name.
            ExprKind::Var(ident) if self.lookup_var(ident).is_none() || expected.is_interface => Ok(Some(ident.clone())),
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

    pub(super) fn build_data_enum_ctor(
        &mut self,
        edef: &EnumDef,
        expected_ty: Type,
        variant: &str,
        payload_arg: Option<&Expr>,
        span: Span,
    ) -> Result<TExpr, CompileError> {
        let Some(idx) = edef.variants.iter().position(|(n, _)| n == variant) else {
            if edef.is_interface {
                return Err(self.no_variants_error(edef, span));
            }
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

    pub(super) fn local_helper_call(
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
                by_index: false,
                runtime_requires: Vec::new(),
            },
            ty: ret_ty,
            span,
        })
    }

    /// Whether a plain copy of the value would be freed a second time.
    pub(super) fn has_one_owner(&self, ty: &Type) -> bool {
        match ty {
            Type::Pointer(_) | Type::Slice(_) => true,
            Type::Enum(key, _) => self.struct_layouts.get(key).is_some_and(|l| l.is_data_enum && !l.is_copyable),
            _ => ty.is_owning_struct(self.struct_layouts),
        }
    }

    fn check_map_intrinsic(
        &mut self,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        match name {
            "__qed_hash" => self.check_hash(args, span),
            "__qed_eq" => self.check_key_equality(args, span),
            "__qed_is_text" => self.check_is_text(args, span),
            "__qed_text" => self.check_key_text(args, span),
            "__qed_clone" => {
                if args.len() != 1 {
                    return Err(self.err("E0318", span, "__qed_clone expects 1 argument"));
                }
                let a = self.check_expr(&args[0])?;
                match &a.ty {
                    Type::Str => self.local_helper_call("clone_str_val", vec![a], Type::Str, span),
                    // A new container gets values of its own.
                    ty if self.has_one_owner(ty)
                        && !matches!(ty, Type::Pointer(_) | Type::Slice(_))
                        && self.lookup_var("self").is_none() =>
                    {
                        Ok(self.check_clone(&a, span)?.unwrap_or(a))
                    }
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
        if sig.has_place {
            return Err(self
                .err("E0301", span, format!("function '{}' gets the place of its call and cannot be used as a function value", sig.display_name))
                .with_hint("wrap it in a function that calls it"));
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
            let p = sig.value_type(pty);
            if matches!(p, Type::Void | Type::Null) {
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
            self.lend_to_interface(&mut ta);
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

        // 3b. Data enum constructor without an expected type.
        if let ExprKind::Var(ident) = &base.kind {
            if self.lookup_var(ident).is_none() {
                self.check_generic_variant(ident, field, None, span)?;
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

        if self.array_layout(&tbase.ty).is_some() {
            return self.array_property(tbase, field, span);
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
        let is_equality = matches!(op, BinOp::Eq | BinOp::Neq);
        // `None == found`: only the other side has the type.
        let known = if is_equality && takes_type(lhs) && !takes_type(rhs) { Some(self.check_expr(rhs)?.ty) } else { None };
        let mut tlhs = self.check_expr_expected(lhs, known.as_ref())?;
        if is_equality && closure_name(&tlhs.ty).is_some() {
            return Err(self.err("E0301", span, format!("values of the type '{}' cannot be compared", tlhs.ty)));
        }
        let compares = is_equality && self.compares_content(&tlhs.ty);
        // `found == None` and `list == []`: the left side has the type.
        let want = compares.then(|| tlhs.ty.clone());
        let mut trhs = self.check_expr_expected(rhs, want.as_ref())?;
        self.fit_operands(&mut tlhs, &mut trhs)?;
        if let (TExprKind::IntLit(a), TExprKind::IntLit(b), true) = (&tlhs.kind, &trhs.kind, tlhs.ty.is_u64() && trhs.ty.is_u64()) {
            let source = &self.module.source;
            if is_written(lhs, source) && is_written(rhs, source) {
                if let Some(result) = fold_u64(op, *a, *b) {
                    let n = result.map_err(|text| self.err("E0301", span, text).with_hint(WRAPS))?;
                    return Ok(TExpr { kind: TExprKind::IntLit(n), ty: tlhs.ty, span });
                }
            }
        }
        if is_equality {
            // `circle == shape` as well as `shape == circle`.
            tlhs = self.to_interface(tlhs, &trhs.ty);
            self.lend_to_interface(&mut tlhs);
            self.lend_to_interface(&mut trhs);
        }
        let compares = is_equality && self.compares_content(&tlhs.ty);
        if compares && tlhs.ty == trhs.ty {
            return Ok(self.same(op, tlhs, trhs, span));
        }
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
                            "integer/bitwise operator requires matching whole numbers, found '{}' and '{}'",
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
            BinOp::UDiv | BinOp::UMod | BinOp::UShr | BinOp::ULt | BinOp::ULte | BinOp::UGt | BinOp::UGte => {
                unreachable!("no program writes these")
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
        if ty != Type::Bool {
            return Ok(narrow::arith(op, tlhs, trhs, span));
        }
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
        self.keep_unbuilt(&Type::Struct(Some(format!("m{target_mod}")), name.to_string()), span)?;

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
                let part = match fname.strip_prefix('_') {
                    Some(at) if name.starts_with(TUPLE) => format!("member {at}"),
                    _ => format!("field '{fname}'"),
                };
                let message = format!("{part} of '{}' expects '{expected_ty}', found '{}'", layout.display_name, te.ty);
                let mut err = self.err("E0301", fexpr.span, message);
                if name.starts_with(TUPLE) {
                    err = err.with_hint("change the value, or the type of the tuple");
                }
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
        self.ensure_by_value(&value_ty, span)?;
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
                if closure_name(&vty).is_some() {
                    let callee = TExpr { kind: TExprKind::LoadLocal(slot), ty: vty, span };
                    return self.call_closure(callee, args, span);
                }
                return Err(self.err(
                    "E0301",
                    span,
                    format!("value '{}' of type '{}' is not callable", name, vty),
                ));
            }
        }
        if module.is_none()
            && matches!(
                name,
                "__qed_hash" | "__qed_eq" | "__qed_is_text" | "__qed_text" | "__qed_clone" | "__qed_offset" | "__qed_address"
            )
        {
            return self.check_map_intrinsic(name, args, span);
        }
        if let Some((newline, to)) = self.print_builtin(name).filter(|_| module.is_none()) {
            return self.check_print(newline, to, args, span);
        }

        if module.is_none() && name == "free" {
            if args.len() != 1 {
                return Err(self.err("E0316", span, "'free' expects exactly 1 argument"));
            }
            let ta = self.check_expr(&args[0])?;
            if let TExprKind::FieldLoad { base, offset, .. } = &ta.kind {
                self.keep_sealed(&base.ty, *offset, args[0].span)?;
            }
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
            // A variable of a module that holds a function.
            let consts = self.consts;
            if let Some(value @ ConstVal::Var { ty: Type::Fn { params, ret }, .. }) = consts.get(&(target_mod_id, name.to_string())) {
                let callee = self.const_val_to_expr(value, span);
                return self.check_indirect_call(callee, params, ret, args, span);
            }
            if let Some(value @ ConstVal::Var { ty, .. }) = consts.get(&(target_mod_id, name.to_string())) {
                if closure_name(ty).is_some() {
                    let callee = self.const_val_to_expr(value, span);
                    return self.call_closure(callee, args, span);
                }
            }
            let label = match module {
                Some(m) => format!("{}.{}", m, name),
                None => name.to_string(),
            };
            let misplaced = module.is_none().then(|| self.misplaced_panic(name, span)).flatten();
            return Err(misplaced.unwrap_or_else(|| self.err("E0317", span, format!("undefined function '{}'", label))));
        };

        let targs = self.check_args(name, sig, None, args, span)?;
        Ok(TExpr {
            kind: TExprKind::Call {
                target_sym: sig.sym_name.clone(),
                callee_key: sig.key.clone(),
                args: targs,
                ret_is_i32: sig.ret_is_i32,
                by_index: false,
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
        if let Some(value) = self.check_type_call(base, name, args, span)? {
            return Ok(value);
        }
        // 1. Imported module call: `mod.func(args...)`
        if let ExprKind::Var(alias) = &base.kind {
            if self.lookup_var(alias).is_none() && self.module.imports.contains_key(alias) {
                return self.check_call(&Some(alias.clone()), name, args, span);
            }
        }

        // 2. Struct method call: `receiver.method(args...)` -> `__impl_Struct__method(receiver, args...)`
        let mut tbase = self.check_expr(base)?;
        self.reach_in_place(&mut tbase)?;
        if name == "clone" && args.is_empty() {
            if let Some(copy) = self.check_clone(&tbase, span)? {
                return Ok(copy);
            }
        }
        if tbase.ty == Type::Str {
            return self.check_text_method(tbase, name, args, span);
        }
        if matches!(tbase.ty, Type::Slice(_)) {
            return self.check_list_method(tbase, name, args, span);
        }
        let (target_mod_id, struct_name) = match &tbase.ty {
            Type::Pointer(inner) => match inner.as_ref() {
                Type::Struct(Some(m_str), sname) => {
                    let mid = m_str
                        .strip_prefix('m')
                        .and_then(|s| s.parse::<usize>().ok())
                        .unwrap_or(self.module.id);
                    (mid, sname.clone())
                }
                object => {
                    let error = self.err("E0317", span, format!("type '{}' has no method '{}'", tbase.ty, name));
                    return Err(match self.interface_of(object) {
                        Some(def) => error.with_hint(format!("write the type without '*': `{}`", def.display_name)),
                        None => error,
                    });
                }
            },
            Type::Struct(Some(m_str), sname) => {
                let mid = m_str
                    .strip_prefix('m')
                    .and_then(|s| s.parse::<usize>().ok())
                    .unwrap_or(self.module.id);
                (mid, sname.clone())
            }
            Type::Enum(key, _) => match key.split_once("::") {
                Some((module, symbol)) => {
                    let id = module.strip_prefix('m').and_then(|id| id.parse().ok());
                    (id.unwrap_or(self.module.id), symbol.to_string())
                }
                None => (self.module.id, key.clone()),
            },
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
                    if closure_name(fty).is_some() {
                        let kind = TExprKind::FieldLoad { base: Box::new(tbase), offset: *offset, field_ty: fty.clone() };
                        return self.call_closure(TExpr { kind, ty: fty.clone(), span }, args, span);
                    }
                }
            }
            if self.vec_layout(&tbase.ty).is_some() {
                return self.check_list_method(tbase, name, args, span);
            }
            return Err(self.err(
                "E0317",
                span,
                match self.interface_of(&tbase.ty) {
                    Some(def) => format!("interface '{}' has no method '{name}'", def.display_name),
                    None => format!("struct '{}' has no method '{}'", struct_name, name),
                },
            ));
        };

        if sig.params.first().is_none_or(|(param, _)| param != "self") {
            return Err(self
                .err("E0317", span, format!("'{struct_name}.{name}' has no 'self' and is not called on a value"))
                .with_hint(format!("write `{struct_name}.{name}(...)`")));
        }
        let owned = sig.param_owned.first().copied().unwrap_or(false);
        let object = self.receiver(tbase, (&sig.params[0].1, owned), &format!("{struct_name}.{name}"), span)?;
        let args = self.check_args(&format!("{struct_name}.{name}"), sig, Some(object), args, span)?;
        Ok(call(sig, args, span))
    }

    /// The object of a call as the method takes it. `self: P` gets a copy of
    /// what a `*P` leads to, like `p[0]`. A `P` serves for `*P` too: it is
    /// passed by its address.
    fn receiver(
        &self, object: TExpr, (wanted, owned): (&Type, bool), method: &str, span: Span,
    ) -> Result<TExpr, CompileError> {
        let whole = match &object.ty {
            Type::Pointer(inner) => inner.as_ref(),
            ty => ty,
        };
        if wanted == whole && wanted != &object.ty {
            if owned && self.has_one_owner(whole) {
                let message = format!("'{method}' takes the parts of the struct with `own self: {wanted}`, but they belong to the object behind the '{}'", object.ty);
                return Err(self
                    .err("E0406", span, message)
                    .with_hint("write `own self` without a type: the method then takes the whole object"));
            }
            // `buffers.rs` tells this from a written `p[0]` by the equal spans.
            let first = TExpr { kind: TExprKind::IntLit(0), ty: Type::Int, span };
            return Ok(load(object, first, wanted.clone(), false, span));
        }
        if wanted == whole || matches!(wanted, Type::Pointer(inner) if **inner == *whole) {
            return Ok(object);
        }
        Err(self
            .err("E0301", span, format!("'{method}' takes a '{wanted}' as 'self' and cannot be called on a '{}'", object.ty))
            .with_hint("write `self` without a type"))
    }
}

/// `None`, `Some(1)`, `Err("x")` or `[]`: the context may have to say the type.
fn takes_type(expr: &Expr) -> bool {
    let is_type = |base: &Expr| matches!(&base.kind, ExprKind::Var(name) if name == "Option" || name == "Result");
    match &expr.kind {
        ExprKind::FieldAccess { base, .. } | ExprKind::MethodCall { base, .. } => is_type(base),
        ExprKind::ArrayLit { elems } => elems.is_empty(),
        _ => false,
    }
}
