use std::collections::HashSet;

use crate::diagnostics::{CompileError, Span};
use crate::sema::effects::has_effects;
use crate::sema::ir::*;
use crate::sema::types::{resolve_type, validate_value_type};
use crate::syntax::ast::*;

use super::place::after_setup;
use super::FnChecker;

impl<'a> FnChecker<'a> {
    pub fn check_block_stmts(&mut self, block: &Block) -> Result<Vec<TStmt>, CompileError> {
        self.push_scope();
        let mut out = Vec::new();
        for stmt in &block.stmts {
            out.push(self.check_stmt(stmt)?);
        }
        self.pop_scope();
        Ok(out)
    }

    pub(super) fn check_stmt(&mut self, stmt: &Stmt) -> Result<TStmt, CompileError> {
        match stmt {
            Stmt::Let { name, ty, init, span } => self.check_let(name, ty, init, *span),
            Stmt::Assign { target, op, value, span } => {
                self.check_assign(target, *op, value, *span)
            }
            Stmt::Match { scrutinee, arms, span } => self.check_match(scrutinee, arms, *span),
            Stmt::Prove { cond, raw_text, message, span } => {
                let tcond = self.check_condition(cond)?;
                if tcond.ty != Type::Bool {
                    return Err(self.err(
                        "E0310",
                        cond.span,
                        format!("'prove' condition must be 'bool', found '{}'", tcond.ty),
                    ));
                }
                Ok(TStmt::Prove {
                    cond: tcond,
                    raw_text: raw_text.clone(),
                    message: message.clone(),
                    runtime_failure: None,
                    span: *span,
                    emit_runtime_check: false,
                })
            }
            Stmt::Expr { expr, span } => {
                if let ExprKind::Call { module: None, name, args, .. } = &expr.kind {
                    if name == "assert" {
                        return self.check_assert(args, *span);
                    }
                }
                Ok(TStmt::Expr(self.check_expr(expr)?))
            }
            Stmt::If { cond, then_block, else_branch, span } => {
                let tcond = self.check_expr(cond)?;
                if tcond.ty != Type::Bool {
                    return Err(self.err(
                        "E0301",
                        cond.span,
                        format!("'if' condition must be 'bool', found '{}'", tcond.ty),
                    ));
                }
                let then_body = self.check_block_stmts(then_block)?;
                let else_body = match else_branch {
                    None => None,
                    Some(ElseBranch::Else(b)) => Some(self.check_block_stmts(b)?),
                    Some(ElseBranch::ElseIf(else_if_stmt)) => {
                        Some(vec![self.check_stmt(else_if_stmt)?])
                    }
                };
                Ok(TStmt::If {
                    cond: tcond,
                    then_body,
                    else_body,
                    span: *span,
                })
            }
            Stmt::While { cond, invariants, body, span } => {
                let tcond = self.check_expr(cond)?;
                if tcond.ty != Type::Bool {
                    return Err(self.err(
                        "E0301",
                        cond.span,
                        format!("'while' condition must be 'bool', found '{}'", tcond.ty),
                    ));
                }
                let tinvs = self.check_invariants(invariants)?;
                self.loop_depth += 1;
                let tbody = self.check_block_stmts(body)?;
                self.loop_depth -= 1;
                Ok(TStmt::While {
                    cond: tcond,
                    invariants: tinvs,
                    body: tbody,
                    span: *span,
                })
            }
            Stmt::For { init, cond, step, invariants, body, span } => {
                self.push_scope();
                let tinit = match init {
                    Some(s) => Some(Box::new(self.check_stmt(s)?)),
                    None => None,
                };
                let before = self.setups.len();
                let tcond = match cond {
                    Some(c) => {
                        let tc = self.check_expr(c)?;
                        if tc.ty != Type::Bool {
                            return Err(self.err(
                                "E0301",
                                c.span,
                                format!("'for' condition must be 'bool', found '{}'", tc.ty),
                            ));
                        }
                        Some(tc)
                    }
                    None => None,
                };
                let tinvs = self.check_invariants(invariants)?;
                let tstep = match step {
                    Some(s) => Some(Box::new(self.check_stmt(s)?)),
                    None => None,
                };
                if self.setups.len() != before {
                    return Err(self
                        .err("E0324", *span, "'?', 'if' and 'match' values cannot be used in the condition or step of a 'for'")
                        .with_hint("compute the value inside of the loop, or use 'while'"));
                }
                self.loop_depth += 1;
                let tbody = self.check_block_stmts(body)?;
                self.loop_depth -= 1;
                self.pop_scope();
                Ok(TStmt::For {
                    init: tinit,
                    cond: tcond,
                    step: tstep,
                    invariants: tinvs,
                    body: tbody,
                    span: *span,
                    iter_source: None,
                })
            }
            Stmt::ForRange {
                var,
                start,
                end,
                invariants,
                body,
                span,
            } => self.check_for_range(var, start, end, invariants, body, *span),
            Stmt::ForIn {
                var,
                iter,
                invariants,
                body,
                span,
            } => self.check_for_in(var, iter, invariants, body, *span),
            Stmt::Return { value, span } => self.check_return(value, *span),
            Stmt::Break { span } => {
                if self.loop_depth == 0 {
                    return Err(self.err("E0312", *span, "'break' can only be used inside a loop"));
                }
                Ok(TStmt::Break)
            }
            Stmt::Continue { span } => {
                if self.loop_depth == 0 {
                    return Err(
                        self.err("E0312", *span, "'continue' can only be used inside a loop"),
                    );
                }
                Ok(TStmt::Continue)
            }
            Stmt::Defer { stmt, span } => {
                self.defer_depth += 1;
                let tstmt = self.check_stmt(stmt);
                self.defer_depth -= 1;
                let tstmt = tstmt?;
                Ok(TStmt::Defer {
                    stmt: Box::new(tstmt),
                    span: *span,
                })
            }
            Stmt::Arena { name, body, span } => {
                let label = name.as_deref().unwrap_or("__arena");
                let arena_slot = self.alloc_anon_slot(label, Type::Ptr);
                let tbody = self.check_block_stmts(body)?;
                Ok(TStmt::Arena {
                    arena_slot,
                    body: tbody,
                    span: *span,
                })
            }
            Stmt::Block(b) => Ok(TStmt::Block(self.check_block_stmts(b)?)),
            Stmt::Yield { value, span } => self.check_yield(value, *span),
        }
    }

    fn check_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let tscrut = self.check_expr(scrutinee)?;
        let sty = tscrut.ty.clone();
        if !matches!(
            sty,
            Type::Int | Type::U8 | Type::Bool | Type::Str | Type::Enum(_, _)
        ) {
            return Err(self.err(
                "E0319",
                scrutinee.span,
                format!("cannot match on value of type '{}'", sty),
            )
            .with_hint("match supports enum, int, u8, bool, and str"));
        }

        if let Type::Enum(ref key, _) = sty {
            if let Some(edef) = self.find_enum_def_by_key(key).cloned() {
                if edef.is_data {
                    return self.check_data_enum_match(tscrut, sty.clone(), &edef, arms, span);
                }
            }
        }

        let tmp_slot = self.alloc_anon_slot("__match", sty.clone());
        let mut checked_arms: Vec<(Option<TExpr>, Vec<TStmt>, Span)> = Vec::new();
        let mut has_wildcard = false;
        let mut covered_enum_vals: HashSet<i64> = HashSet::new();

        for arm in arms {
            if has_wildcard {
                return Err(self.err(
                    "E0319",
                    arm.span,
                    "unreachable match arm after wildcard '_'",
                ));
            }
            let pat = match &arm.pattern {
                MatchPattern::Wildcard => {
                    has_wildcard = true;
                    None
                }
                MatchPattern::Expr(pexpr) => {
                    let tp = self.check_expr_expected(pexpr, Some(&sty))?;
                    if tp.ty != sty {
                        return Err(self.err(
                            "E0301",
                            pexpr.span,
                            format!("match pattern expects '{}', found '{}'", sty, tp.ty),
                        ));
                    }
                    if let (Type::Enum(_, _), TExprKind::IntLit(v)) = (&sty, &tp.kind) {
                        covered_enum_vals.insert(*v);
                    }
                    if let TExprKind::BoolLit(value) = tp.kind {
                        covered_enum_vals.insert(value as i64);
                    }
                    Some(tp)
                }
            };
            let body = self.check_block_stmts(&arm.body)?;
            checked_arms.push((pat, body, arm.span));
        }

        // Exhaustiveness check for enums!
        let mut is_exhaustive_enum = false;
        if let Type::Enum(ref key, ref ename) = sty {
            if !has_wildcard {
                if let Some(edef) = self.enums.values().find(|e| &e.canonical_key == key) {
                    let missing: Vec<&str> = edef
                        .variants
                        .iter()
                        .filter(|(_, val)| !covered_enum_vals.contains(val))
                        .map(|(n, _)| n.as_str())
                        .collect();
                    if !missing.is_empty() {
                        return Err(self
                            .err(
                                "E0319",
                                span,
                                format!(
                                    "non-exhaustive match on enum '{}': missing variant(s): {}",
                                    ename,
                                    missing.join(", ")
                                ),
                            )
                            .with_hint("handle all variants or add a wildcard arm `_ => { ... }`"));
                    }
                    is_exhaustive_enum = true;
                }
            }
        }

        // Desugar match into StoreLocal + nested If/Else chain
        let both = sty == Type::Bool && covered_enum_vals.len() == 2;
        let mut chain: Option<Vec<TStmt>> = None;
        for (pat, body, arm_span) in checked_arms.into_iter().rev() {
            match pat {
                Some(_) if both && chain.is_none() => chain = Some(body),
                None => {
                    chain = Some(body);
                }
                Some(pexpr) => {
                    let last = is_exhaustive_enum && chain.is_none();
                    let cond = TExpr {
                        kind: TExprKind::Binary {
                            op: BinOp::Eq,
                            lhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(tmp_slot),
                                ty: sty.clone(),
                                span: arm_span,
                            }),
                            rhs: Box::new(pexpr),
                            check_div_zero: false,
                        },
                        ty: Type::Bool,
                        span: arm_span,
                    };
                    if last {
                        // The arms above handle all other variants. The prover drops
                        // the check unless the value may be none of them.
                        let message = format!("match on '{sty}' got a value that is not one of its variants");
                        let guard = TStmt::Prove {
                            cond,
                            raw_text: String::new(),
                            message: None,
                            runtime_failure: Some(message),
                            span: arm_span,
                            emit_runtime_check: false,
                        };
                        chain = Some(std::iter::once(guard).chain(body).collect());
                        continue;
                    }
                    chain = Some(vec![TStmt::If {
                        cond,
                        then_body: body,
                        else_body: chain,
                        span: arm_span,
                    }]);
                }
            }
        }

        let mut stmts = vec![TStmt::StoreLocal {
            slot: tmp_slot,
            value: tscrut,
            span,
        }];
        if let Some(c) = chain {
            stmts.extend(c);
        }
        Ok(TStmt::Block(stmts))
    }

    fn parse_data_enum_pattern(
        &self,
        pexpr: &Expr,
        edef: &EnumDef,
    ) -> Result<(String, Option<String>), CompileError> {
        match &pexpr.kind {
            ExprKind::FieldAccess { base, field } => {
                let Some(ename) = self.data_enum_base(base, edef)? else {
                    return Err(self.err(
                        "E0319",
                        pexpr.span,
                        format!("invalid match pattern for enum '{}'", edef.display_name),
                    ));
                };
                if ename != edef.display_name {
                    return Err(self.err(
                        "E0319",
                        pexpr.span,
                        format!(
                            "pattern for enum '{}' cannot match '{}'",
                            edef.display_name, ename
                        ),
                    ));
                }
                Ok((field.clone(), None))
            }
            ExprKind::MethodCall { base, name, args, .. } => {
                let Some(ename) = self.data_enum_base(base, edef)? else {
                    return Err(self.err(
                        "E0319",
                        pexpr.span,
                        format!("invalid match pattern for enum '{}'", edef.display_name),
                    ));
                };
                if ename != edef.display_name {
                    return Err(self.err(
                        "E0319",
                        pexpr.span,
                        format!(
                            "pattern for enum '{}' cannot match '{}'",
                            edef.display_name, ename
                        ),
                    ));
                }
                if args.len() != 1 {
                    return Err(self.err(
                        "E0318",
                        pexpr.span,
                        format!(
                            "variant pattern '{}.{}' expects exactly 1 binding",
                            ename, name
                        ),
                    ));
                }
                let binding = match &args[0].kind {
                    ExprKind::Var(bname) => Some(bname.clone()),
                    _ => {
                        return Err(self.err(
                            "E0318",
                            args[0].span,
                            "enum variant pattern binding must be a variable name (or `_`)",
                        ));
                    }
                };
                Ok((name.clone(), binding))
            }
            _ => Err(self.err(
                "E0319",
                pexpr.span,
                format!("invalid match pattern for enum '{}'", edef.display_name),
            )),
        }
    }

    fn check_data_enum_match(
        &mut self,
        tscrut: TExpr,
        sty: Type,
        edef: &EnumDef,
        arms: &[MatchArm],
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let tmp_slot = self.alloc_anon_slot("__match", sty.clone());
        let mut has_wildcard = false;
        let mut covered: HashSet<i64> = HashSet::new();
        let mut checked: Vec<(Option<(i64, Vec<TStmt>, Span)>, Vec<TStmt>, Span)> = Vec::new();

        for arm in arms {
            if has_wildcard {
                return Err(self.err(
                    "E0319",
                    arm.span,
                    "unreachable match arm after wildcard '_'",
                ));
            }
            match &arm.pattern {
                MatchPattern::Wildcard => {
                    has_wildcard = true;
                    let body = self.check_block_stmts(&arm.body)?;
                    checked.push((None, body, arm.span));
                }
                MatchPattern::Expr(pexpr) => {
                    let (vname, binding) = self.parse_data_enum_pattern(pexpr, edef)?;
                    let Some(idx) = edef.variants.iter().position(|(n, _)| *n == vname) else {
                        let avail: Vec<&str> =
                            edef.variants.iter().map(|(n, _)| n.as_str()).collect();
                        return Err(self
                            .err(
                                "E0319",
                                pexpr.span,
                                format!(
                                    "enum '{}' has no variant '{}'",
                                    edef.display_name, vname
                                ),
                            )
                            .with_hint(format!("available variants: {}", avail.join(", "))));
                    };
                    let tag = edef.variants[idx].1;
                    if !covered.insert(tag) {
                        return Err(self.err(
                            "E0319",
                            arm.span,
                            format!(
                                "unreachable/duplicate match arm for variant '{}'",
                                vname
                            ),
                        ));
                    }
                    let payload_ty = edef.payloads.get(idx).cloned().flatten();
                    let mut body = Vec::new();
                    match (payload_ty, binding) {
                        (Some(pty), Some(bname)) => {
                            self.push_scope();
                            if bname != "_" {
                                let bslot = self.declare_var(&bname, pty.clone(), pexpr.span)?;
                                body.push(TStmt::StoreLocal {
                                    slot: bslot,
                                    value: TExpr {
                                        kind: TExprKind::FieldLoad {
                                            base: Box::new(TExpr {
                                                kind: TExprKind::LoadLocal(tmp_slot),
                                                ty: sty.clone(),
                                                span: arm.span,
                                            }),
                                            offset: 8,
                                            field_ty: pty.clone(),
                                        },
                                        ty: pty.clone(),
                                        span: pexpr.span,
                                    },
                                    span: pexpr.span,
                                });
                            }
                            let arm_body = self.check_block_stmts(&arm.body)?;
                            self.pop_scope();
                            body.extend(arm_body);
                        }
                        (Some(_), None) => {
                            return Err(self.err(
                                "E0318",
                                pexpr.span,
                                format!(
                                    "variant pattern '{}.{}' requires a binding",
                                    edef.display_name, vname
                                ),
                            ));
                        }
                        (None, Some(bname)) => {
                            if bname != "_" {
                                return Err(self.err(
                                    "E0318",
                                    pexpr.span,
                                    format!(
                                        "variant '{}.{}' has no payload to bind",
                                        edef.display_name, vname
                                    ),
                                ));
                            }
                            body = self.check_block_stmts(&arm.body)?;
                        }
                        (None, None) => {
                            body = self.check_block_stmts(&arm.body)?;
                        }
                    }
                    checked.push((Some((tag, body, arm.span)), Vec::new(), arm.span));
                }
            }
        }

        if !has_wildcard {
            let missing: Vec<&str> = edef
                .variants
                .iter()
                .filter(|(_, val)| !covered.contains(val))
                .map(|(n, _)| n.as_str())
                .collect();
            if !missing.is_empty() {
                return Err(self
                    .err(
                        "E0319",
                        span,
                        format!(
                            "non-exhaustive match on enum '{}': missing variant(s): {}",
                            edef.display_name,
                            missing.join(", ")
                        ),
                    )
                    .with_hint("handle all variants or add a wildcard arm `_ => { ... }`"));
            }
        }

        let tag_expr = TExpr {
            kind: TExprKind::FieldLoad {
                base: Box::new(TExpr {
                    kind: TExprKind::LoadLocal(tmp_slot),
                    ty: sty.clone(),
                    span,
                }),
                offset: 0,
                field_ty: Type::Int,
            },
            ty: Type::Int,
            span,
        };
        let exhaustive = has_wildcard || covered.len() == edef.variants.len();
        let mut chain: Option<Vec<TStmt>> = None;
        for (pat, fallback_body, arm_span) in checked.into_iter().rev() {
            match pat {
                None => {
                    chain = Some(fallback_body);
                }
                Some((_tag, body, _)) if exhaustive && chain.is_none() => {
                    chain = Some(body);
                }
                Some((tag, body, _)) => {
                    let cond = TExpr {
                        kind: TExprKind::Binary {
                            op: BinOp::Eq,
                            lhs: Box::new(tag_expr.clone()),
                            rhs: Box::new(TExpr {
                                kind: TExprKind::IntLit(tag),
                                ty: Type::Int,
                                span: arm_span,
                            }),
                            check_div_zero: false,
                        },
                        ty: Type::Bool,
                        span: arm_span,
                    };
                    let else_body = chain.take();
                    chain = Some(vec![TStmt::If {
                        cond,
                        then_body: body,
                        else_body,
                        span: arm_span,
                    }]);
                }
            }
        }
        let mut stmts = vec![TStmt::StoreLocal {
            slot: tmp_slot,
            value: tscrut,
            span,
        }];
        if let Some(c) = chain {
            stmts.extend(c);
        }
        Ok(TStmt::Block(stmts))
    }

    fn check_let(
        &mut self,
        name: &str,
        ty: &Option<Type>,
        init: &Expr,
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let mut init_expr;
        let var_ty = match ty {
            Some(raw_ty) => {
                let expected = resolve_type(
                    self.module,
                    raw_ty,
                    span,
                    self.struct_exists,
                    self.enums,
                    false,
                )?;
                validate_value_type(self.module, &expected, span, false)?;
                self.ensure_value_copyable(&expected, span)?;
                init_expr = self.check_expr_expected(init, Some(&expected))?;
                if !self.types_compatible(&expected, &init_expr.ty) {
                    let mut err = self.err(
                        "E0301",
                        init.span,
                        format!(
                            "type mismatch in 'let {}': expected '{}', found '{}'",
                            name, expected, init_expr.ty
                        ),
                    );
                    if let Some(h) = self.mismatch_hint(&expected, &init_expr.ty) {
                        err = err.with_hint(h);
                    }
                    return Err(err);
                }
                if init_expr.ty == Type::Null {
                    init_expr.ty = expected.clone();
                }
                expected
            }
            None => {
                init_expr = self.check_expr(init)?;
                if init_expr.ty == Type::Void || init_expr.ty == Type::Null {
                    return Err(self
                        .err(
                            "E0301",
                            init.span,
                            format!("cannot infer type of '{}' from '{}'", name, init_expr.ty),
                        )
                        .with_hint(
                            "add an explicit type annotation like `let p: *float = null;`",
                        ));
                }
                self.ensure_value_copyable(&init_expr.ty, span)?;
                init_expr.ty.clone()
            }
        };
        self.ensure_value_copyable(&var_ty, span)?;
        let slot = self.declare_var(name, var_ty, span)?;
        Ok(TStmt::StoreLocal {
            slot,
            value: init_expr,
            span,
        })
    }

    fn check_assign(
        &mut self,
        target: &AssignTarget,
        op: AssignOp,
        value: &Expr,
        span: Span,
    ) -> Result<TStmt, CompileError> {
        match target {
            AssignTarget::Var(name) => {
                let Some((slot, var_ty)) = self.lookup_var(name) else {
                    return Err(self.err("E0309", span, format!("undefined variable '{}'", name)));
                };
                let rhs = self.check_expr_expected(value, Some(&var_ty))?;
                let final_val = self.build_assign_value(
                    TExpr {
                        kind: TExprKind::LoadLocal(slot),
                        ty: var_ty.clone(),
                        span,
                    },
                    &var_ty,
                    op,
                    rhs,
                    span,
                )?;
                Ok(TStmt::StoreLocal {
                    slot,
                    value: final_val,
                    span,
                })
            }
            AssignTarget::Index { base, index } => {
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
                let rhs = self.check_expr_expected(value, Some(&elem_ty))?;
                let mut setup = Vec::new();
                let later = has_effects(&rhs) || has_effects(&tbase);
                let tbase = self.settle_indices(tbase, later || has_effects(&tidx), &mut setup);
                let tidx = self.settle_index(tidx, later, &mut setup);
                let (tbase, rhs) = self.settle_compound(tbase, op, rhs, &mut setup);
                let cur_load = TExpr {
                    kind: TExprKind::IndexLoad {
                        base: Box::new(tbase.clone()),
                        index: Box::new(tidx.clone()),
                        elem_ty: elem_ty.clone(),
                        is_slice,
                        check_bounds: false,
                    },
                    ty: elem_ty.clone(),
                    span,
                };
                let final_val = self.build_assign_value(cur_load, &elem_ty, op, rhs, span)?;
                let final_val = self.settle_value(final_val, &tbase, &elem_ty, &mut setup);
                let store = TStmt::StoreIndex {
                    base: tbase,
                    index: tidx,
                    elem_ty,
                    is_slice,
                    check_bounds: false,
                    value: final_val,
                    span,
                };
                Ok(after_setup(setup, store))
            }
            AssignTarget::Field { base, field } => {
                let tbase = self.check_expr(base)?;
                let (offset, field_ty) = self.lookup_struct_field(&tbase.ty, field, span)?;
                let rhs = self.check_expr_expected(value, Some(&field_ty))?;
                let mut setup = Vec::new();
                let later = has_effects(&rhs) || has_effects(&tbase);
                let tbase = self.settle_indices(tbase, later, &mut setup);
                let (tbase, rhs) = self.settle_compound(tbase, op, rhs, &mut setup);
                let cur_load = TExpr {
                    kind: TExprKind::FieldLoad {
                        base: Box::new(tbase.clone()),
                        offset,
                        field_ty: field_ty.clone(),
                    },
                    ty: field_ty.clone(),
                    span,
                };
                let final_val = self.build_assign_value(cur_load, &field_ty, op, rhs, span)?;
                let final_val = self.settle_value(final_val, &tbase, &field_ty, &mut setup);
                let store = TStmt::StoreField {
                    base: tbase,
                    offset,
                    field_ty,
                    value: final_val,
                    span,
                };
                Ok(after_setup(setup, store))
            }
        }
    }

    fn check_return(&mut self, value: &Option<Expr>, span: Span) -> Result<TStmt, CompileError> {
        match (value, &self.return_type.clone()) {
            (None, Type::Void) => Ok(TStmt::Return {
                value: None,
                span,
                runtime_ensures: Vec::new(),
            }),
            (None, expected) => Err(self.err(
                "E0305",
                span,
                format!("expected return value of type '{}'", expected),
            )),
            (Some(expr), Type::Void) => {
                Err(self.err("E0305", expr.span, "cannot return a value from a 'void' function"))
            }
            (Some(expr), expected) => {
                let mut texpr = self.check_expr_expected(expr, Some(expected))?;
                if !self.types_compatible(expected, &texpr.ty) {
                    let mut err = self.err(
                        "E0301",
                        expr.span,
                        format!(
                            "return type mismatch: expected '{}', found '{}'",
                            expected, texpr.ty
                        ),
                    );
                    if let Some(h) = self.mismatch_hint(expected, &texpr.ty) {
                        err = err.with_hint(h);
                    }
                    return Err(err);
                }
                if texpr.ty == Type::Null {
                    texpr.ty = expected.clone();
                }
                Ok(TStmt::Return {
                    value: Some(texpr),
                    span,
                    runtime_ensures: Vec::new(),
                })
            }
        }
    }

    fn check_assert(&mut self, args: &[Expr], span: Span) -> Result<TStmt, CompileError> {
        if args.is_empty() || args.len() > 2 {
            return Err(self.err(
                "E0311",
                span,
                "assert expects 1 or 2 arguments: assert(cond) or assert(cond, \"msg\")",
            ));
        }
        let tcond = self.check_expr(&args[0])?;
        if tcond.ty != Type::Bool {
            return Err(self.err(
                "E0311",
                args[0].span,
                format!("'assert' condition must be 'bool', found '{}'", tcond.ty),
            ));
        }
        let msg = if args.len() == 2 {
            match &args[1].kind {
                ExprKind::StrLit(s) => s.clone(),
                _ => {
                    return Err(self.err(
                        "E0311",
                        args[1].span,
                        "second argument to 'assert' must be a string literal",
                    ));
                }
            }
        } else {
            "assertion failed".to_string()
        };
        Ok(TStmt::Assert {
            cond: tcond,
            message: msg,
            location: format!("{}:{}", self.module.display_name, span.line),
            span,
        })
    }

    /// The condition of `prove` or `invariant`.
    fn check_condition(&mut self, cond: &Expr) -> Result<TExpr, CompileError> {
        let outer = std::mem::replace(&mut self.in_contract, true);
        let checked = self.check_expr(cond);
        self.in_contract = outer;
        checked
    }

    fn check_invariants(&mut self, invs: &[ContractClause]) -> Result<Vec<TContract>, CompileError> {
        let mut out = Vec::new();
        for inv in invs {
            let te = self.check_condition(&inv.expr)?;
            if te.ty != Type::Bool {
                return Err(self.err(
                    "E0310",
                    inv.span,
                    format!("'invariant' must be 'bool', found '{}'", te.ty),
                ));
            }
            out.push(TContract {
                expr: te,
                raw_text: inv.raw_text.clone(),
                span: inv.span,
                runtime_check: false,
                counter: None,
            });
        }
        Ok(out)
    }

    fn check_for_range(
        &mut self,
        var: &str,
        start: &Expr,
        end: &Expr,
        invariants: &[ContractClause],
        body: &Block,
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let tstart = self.check_expr(start)?;
        let tend = self.check_expr(end)?;
        if tstart.ty != Type::Int || tend.ty != Type::Int {
            return Err(self.err(
                "E0301",
                span,
                format!(
                    "'for .. in start..end' requires 'int' bounds, found '{}' and '{}'",
                    tstart.ty, tend.ty
                ),
            ));
        }

        self.push_scope();
        let start_slot = self.alloc_anon_slot("__range_start", Type::Int);
        let end_slot = self.alloc_anon_slot("__range_end", Type::Int);
        let var_slot = self.declare_var(var, Type::Int, span)?;

        let mut tinvs = vec![TContract {
            expr: TExpr {
                kind: TExprKind::Binary {
                    op: BinOp::And,
                    lhs: Box::new(TExpr {
                        kind: TExprKind::Binary {
                            op: BinOp::Gte,
                            lhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(var_slot),
                                ty: Type::Int,
                                span,
                            }),
                            rhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(start_slot),
                                ty: Type::Int,
                                span,
                            }),
                            check_div_zero: false,
                        },
                        ty: Type::Bool,
                        span,
                    }),
                    rhs: Box::new(TExpr {
                        kind: TExprKind::Binary {
                            op: BinOp::Lte,
                            lhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(var_slot),
                                ty: Type::Int,
                                span,
                            }),
                            rhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(end_slot),
                                ty: Type::Int,
                                span,
                            }),
                            check_div_zero: false,
                        },
                        ty: Type::Bool,
                        span,
                    }),
                    check_div_zero: false,
                },
                ty: Type::Bool,
                span,
            },
            raw_text: format!("{} >= start && {} <= end", var, var),
            span,
            runtime_check: false,
            counter: Some(var_slot),
        }];
        tinvs.extend(self.check_invariants(invariants)?);

        self.loop_depth += 1;
        let tbody = self.check_block_stmts(body)?;
        self.loop_depth -= 1;
        self.pop_scope();

        let guard = TExpr {
            kind: TExprKind::Binary {
                op: BinOp::Lt,
                lhs: Box::new(TExpr {
                    kind: TExprKind::LoadLocal(start_slot),
                    ty: Type::Int,
                    span,
                }),
                rhs: Box::new(TExpr {
                    kind: TExprKind::LoadLocal(end_slot),
                    ty: Type::Int,
                    span,
                }),
                check_div_zero: false,
            },
            ty: Type::Bool,
            span,
        };

        let for_stmt = TStmt::For {
            init: Some(Box::new(TStmt::StoreLocal {
                slot: var_slot,
                value: TExpr {
                    kind: TExprKind::LoadLocal(start_slot),
                    ty: Type::Int,
                    span,
                },
                span,
            })),
            cond: Some(TExpr {
                kind: TExprKind::Binary {
                    op: BinOp::Lt,
                    lhs: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(var_slot),
                        ty: Type::Int,
                        span,
                    }),
                    rhs: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(end_slot),
                        ty: Type::Int,
                        span,
                    }),
                    check_div_zero: false,
                },
                ty: Type::Bool,
                span,
            }),
            step: Some(Box::new(TStmt::StoreLocal {
                slot: var_slot,
                value: TExpr {
                    kind: TExprKind::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(TExpr {
                            kind: TExprKind::LoadLocal(var_slot),
                            ty: Type::Int,
                            span,
                        }),
                        rhs: Box::new(TExpr {
                            kind: TExprKind::IntLit(1),
                            ty: Type::Int,
                            span,
                        }),
                        check_div_zero: false,
                    },
                    ty: Type::Int,
                    span,
                },
                span,
            })),
            invariants: tinvs,
            body: tbody,
            span,
            iter_source: None,
        };

        Ok(TStmt::Block(vec![
            TStmt::StoreLocal {
                slot: start_slot,
                value: tstart,
                span,
            },
            TStmt::StoreLocal {
                slot: end_slot,
                value: tend,
                span,
            },
            TStmt::If {
                cond: guard,
                then_body: vec![for_stmt],
                else_body: None,
                span,
            },
        ]))
    }

    fn check_for_in(
        &mut self,
        var: &str,
        iter: &Expr,
        invariants: &[ContractClause],
        body: &Block,
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let titer = self.check_expr(iter)?;

        enum IterKind {
            Slice,
            Str,
            Vec { data_off: usize, len_off: usize },
        }

        let (kind, elem_ty) = match &titer.ty {
            Type::Slice(inner) => (IterKind::Slice, inner.as_ref().clone()),
            Type::Str => (IterKind::Str, Type::U8),
            Type::Pointer(inner) => {
                let layout_info = match inner.as_ref() {
                    Type::Struct(Some(m), name) => {
                        let key = format!("{}::{}", m, name);
                        self.struct_layouts
                            .get(&key)
                            .and_then(|l| l.live_elems.clone())
                    }
                    _ => None,
                };
                match layout_info {
                    Some((data_off, len_off, elem)) => (
                        IterKind::Vec { data_off, len_off },
                        elem,
                    ),
                    None => {
                        return Err(self
                            .err(
                                "E0301",
                                iter.span,
                                format!("cannot iterate over value of type '{}'", titer.ty),
                            )
                            .with_hint(
                                "`for x in expr` iterates over slices `T[]`, `str`, and `std.vec.Vec<T>` (or use `for i in 0..n`)",
                            ));
                    }
                }
            }
            other => {
                return Err(self
                    .err(
                        "E0301",
                        iter.span,
                        format!("cannot iterate over value of type '{}'", other),
                    )
                    .with_hint(
                        "`for x in expr` iterates over slices `T[]`, `str`, and `std.vec.Vec<T>` (or use `for i in 0..n`)",
                    ));
            }
        };

        let vec_source_slot = match kind {
            IterKind::Vec { .. } => {
                if let ExprKind::Var(name) = &iter.kind {
                    self.lookup_var(name).map(|(s, _)| s)
                } else {
                    None
                }
            }
            _ => None,
        };

        self.push_scope();
        let iter_slot = self.alloc_anon_slot("__for_iter", titer.ty.clone());
        let len_slot = self.alloc_anon_slot("__for_len", Type::Int);
        let idx_slot = self.alloc_anon_slot("__for_idx", Type::Int);
        let data_slot = match kind {
            IterKind::Vec { .. } => Some(self.alloc_anon_slot("__for_data", Type::Ptr)),
            _ => None,
        };
        // Fix the concrete data pointer type for Vec iteration.
        let data_ptr_ty = match kind {
            IterKind::Vec { .. } => Some(Type::Pointer(Box::new(elem_ty.clone()))),
            _ => None,
        };
        if let (Some(ds), Some(dt)) = (data_slot, data_ptr_ty.clone()) {
            self.slot_types[ds] = dt;
        }

        let mut tinvs = vec![TContract {
            expr: TExpr {
                kind: TExprKind::Binary {
                    op: BinOp::And,
                    lhs: Box::new(TExpr {
                        kind: TExprKind::Binary {
                            op: BinOp::Gte,
                            lhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(idx_slot),
                                ty: Type::Int,
                                span,
                            }),
                            rhs: Box::new(TExpr {
                                kind: TExprKind::IntLit(0),
                                ty: Type::Int,
                                span,
                            }),
                            check_div_zero: false,
                        },
                        ty: Type::Bool,
                        span,
                    }),
                    rhs: Box::new(TExpr {
                        kind: TExprKind::Binary {
                            op: BinOp::Lte,
                            lhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(idx_slot),
                                ty: Type::Int,
                                span,
                            }),
                            rhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(len_slot),
                                ty: Type::Int,
                                span,
                            }),
                            check_div_zero: false,
                        },
                        ty: Type::Bool,
                        span,
                    }),
                    check_div_zero: false,
                },
                ty: Type::Bool,
                span,
            },
            raw_text: "0 <= __for_idx && __for_idx <= __for_len".to_string(),
            span,
            runtime_check: false,
            counter: Some(idx_slot),
        }];
        tinvs.extend(self.check_invariants(invariants)?);

        self.push_scope();
        let var_slot = self.declare_var(var, elem_ty.clone(), span)?;
        self.loop_depth += 1;

        let elem_expr = match &kind {
            IterKind::Slice => TExpr {
                kind: TExprKind::IndexLoad {
                    base: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(iter_slot),
                        ty: titer.ty.clone(),
                        span,
                    }),
                    index: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(idx_slot),
                        ty: Type::Int,
                        span,
                    }),
                    elem_ty: elem_ty.clone(),
                    is_slice: true,
                    check_bounds: false,
                },
                ty: elem_ty.clone(),
                span,
            },
            IterKind::Str => TExpr {
                kind: TExprKind::IndexLoad {
                    base: Box::new(TExpr {
                        kind: TExprKind::Cast {
                            expr: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(iter_slot),
                                ty: Type::Str,
                                span,
                            }),
                            from_ty: Type::Str,
                            to_ty: Type::Pointer(Box::new(Type::U8)),
                        },
                        ty: Type::Pointer(Box::new(Type::U8)),
                        span,
                    }),
                    index: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(idx_slot),
                        ty: Type::Int,
                        span,
                    }),
                    elem_ty: Type::U8,
                    is_slice: false,
                    check_bounds: false,
                },
                ty: Type::U8,
                span,
            },
            IterKind::Vec { .. } => {
                let ds = data_slot.unwrap();
                let dty = data_ptr_ty.clone().unwrap();
                TExpr {
                    kind: TExprKind::IndexLoad {
                        base: Box::new(TExpr {
                            kind: TExprKind::LoadLocal(ds),
                            ty: dty.clone(),
                            span,
                        }),
                        index: Box::new(TExpr {
                            kind: TExprKind::LoadLocal(idx_slot),
                            ty: Type::Int,
                            span,
                        }),
                        elem_ty: elem_ty.clone(),
                        is_slice: false,
                        check_bounds: false,
                    },
                    ty: elem_ty.clone(),
                    span,
                }
            }
        };

        let mut tbody = Vec::with_capacity(body.stmts.len() + 1);
        tbody.push(TStmt::StoreLocal {
            slot: var_slot,
            value: elem_expr,
            span,
        });
        for s in &body.stmts {
            tbody.push(self.check_stmt(s)?);
        }
        self.loop_depth -= 1;
        self.pop_scope();
        self.pop_scope();

        let guard = TExpr {
            kind: TExprKind::Binary {
                op: BinOp::Lt,
                lhs: Box::new(TExpr {
                    kind: TExprKind::IntLit(0),
                    ty: Type::Int,
                    span,
                }),
                rhs: Box::new(TExpr {
                    kind: TExprKind::LoadLocal(len_slot),
                    ty: Type::Int,
                    span,
                }),
                check_div_zero: false,
            },
            ty: Type::Bool,
            span,
        };

        let for_stmt = TStmt::For {
            init: Some(Box::new(TStmt::StoreLocal {
                slot: idx_slot,
                value: TExpr {
                    kind: TExprKind::IntLit(0),
                    ty: Type::Int,
                    span,
                },
                span,
            })),
            cond: Some(TExpr {
                kind: TExprKind::Binary {
                    op: BinOp::Lt,
                    lhs: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(idx_slot),
                        ty: Type::Int,
                        span,
                    }),
                    rhs: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(len_slot),
                        ty: Type::Int,
                        span,
                    }),
                    check_div_zero: false,
                },
                ty: Type::Bool,
                span,
            }),
            step: Some(Box::new(TStmt::StoreLocal {
                slot: idx_slot,
                value: TExpr {
                    kind: TExprKind::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(TExpr {
                            kind: TExprKind::LoadLocal(idx_slot),
                            ty: Type::Int,
                            span,
                        }),
                        rhs: Box::new(TExpr {
                            kind: TExprKind::IntLit(1),
                            ty: Type::Int,
                            span,
                        }),
                        check_div_zero: false,
                    },
                    ty: Type::Int,
                    span,
                },
                span,
            })),
            invariants: tinvs,
            body: tbody,
            span,
            iter_source: vec_source_slot,
        };

        let zero_len_init = TStmt::StoreLocal {
            slot: len_slot,
            value: TExpr {
                kind: TExprKind::IntLit(0),
                ty: Type::Int,
                span,
            },
            span,
        };

        let loop_guard = TStmt::If {
            cond: guard,
            then_body: vec![for_stmt],
            else_body: None,
            span,
        };

        match kind {
            IterKind::Slice => Ok(TStmt::Block(vec![
                TStmt::StoreLocal {
                    slot: iter_slot,
                    value: titer.clone(),
                    span,
                },
                TStmt::StoreLocal {
                    slot: len_slot,
                    value: TExpr {
                        kind: TExprKind::SliceLen {
                            slice: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(iter_slot),
                                ty: titer.ty,
                                span,
                            }),
                        },
                        ty: Type::Int,
                        span,
                    },
                    span,
                },
                loop_guard,
            ])),
            IterKind::Str => {
                let not_null = TExpr {
                    kind: TExprKind::Binary {
                        op: BinOp::Neq,
                        lhs: Box::new(TExpr {
                            kind: TExprKind::LoadLocal(iter_slot),
                            ty: Type::Str,
                            span,
                        }),
                        rhs: Box::new(TExpr {
                            kind: TExprKind::NullLit,
                            ty: Type::Null,
                            span,
                        }),
                        check_div_zero: false,
                    },
                    ty: Type::Bool,
                    span,
                };
                Ok(TStmt::Block(vec![
                    TStmt::StoreLocal {
                        slot: iter_slot,
                        value: titer.clone(),
                        span,
                    },
                    zero_len_init,
                    TStmt::If {
                        cond: not_null,
                        then_body: vec![
                            TStmt::StoreLocal {
                                slot: len_slot,
                                value: TExpr {
                                    kind: TExprKind::StrLen {
                                        expr: Box::new(TExpr {
                                            kind: TExprKind::LoadLocal(iter_slot),
                                            ty: Type::Str,
                                            span,
                                        }),
                                    },
                                    ty: Type::Int,
                                    span,
                                },
                                span,
                            },
                            loop_guard,
                        ],
                        else_body: None,
                        span,
                    },
                ]))
            }
            IterKind::Vec { data_off, len_off } => {
                let iter_ptr_ty = titer.ty.clone();
                let not_null = TExpr {
                    kind: TExprKind::Binary {
                        op: BinOp::Neq,
                        lhs: Box::new(TExpr {
                            kind: TExprKind::LoadLocal(iter_slot),
                            ty: iter_ptr_ty.clone(),
                            span,
                        }),
                        rhs: Box::new(TExpr {
                            kind: TExprKind::NullLit,
                            ty: Type::Null,
                            span,
                        }),
                        check_div_zero: false,
                    },
                    ty: Type::Bool,
                    span,
                };
                let ds = data_slot.unwrap();
                let dty = data_ptr_ty.clone().unwrap();
                Ok(TStmt::Block(vec![
                    TStmt::StoreLocal {
                        slot: iter_slot,
                        value: titer.clone(),
                        span,
                    },
                    zero_len_init,
                    TStmt::If {
                        cond: not_null,
                        then_body: vec![
                            TStmt::StoreLocal {
                                slot: len_slot,
                                value: TExpr {
                                    kind: TExprKind::FieldLoad {
                                        base: Box::new(TExpr {
                                            kind: TExprKind::LoadLocal(iter_slot),
                                            ty: iter_ptr_ty.clone(),
                                            span,
                                        }),
                                        offset: len_off,
                                        field_ty: Type::Int,
                                    },
                                    ty: Type::Int,
                                    span,
                                },
                                span,
                            },
                            TStmt::StoreLocal {
                                slot: ds,
                                value: TExpr {
                                    kind: TExprKind::FieldLoad {
                                        base: Box::new(TExpr {
                                            kind: TExprKind::LoadLocal(iter_slot),
                                            ty: iter_ptr_ty.clone(),
                                            span,
                                        }),
                                        offset: data_off,
                                        field_ty: dty.clone(),
                                    },
                                    ty: dty,
                                    span,
                                },
                                span,
                            },
                            loop_guard,
                        ],
                        else_body: None,
                        span,
                    },
                ]))
            }
        }
    }
}
