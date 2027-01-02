//! `match`: patterns, exhaustiveness, and the chain of `if`s it becomes.
use std::collections::HashSet;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::*;
use crate::syntax::ast::*;

use super::FnChecker;

/// For a constant that was meant as a name.
pub(super) fn new_name(constant: &str) -> String {
    format!("'{constant}' is a constant, so the pattern compares with it; use another name to name the value")
}

/// A checked arm. No condition means that it takes everything.
struct Arm {
    cond: Option<TExpr>,
    body: Vec<TStmt>,
    span: Span,
}

impl FnChecker<'_> {
    pub(super) fn check_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        span: Span,
    ) -> Result<TStmt, CompileError> {
        if scrutinee.is_tuple_literal() && !arms.iter().any(|arm| self.names_whole(&arm.pattern)) {
            return self.match_parts(scrutinee, arms, span);
        }
        let value = self.check_expr(scrutinee)?;
        let ty = value.ty.clone();
        for arm in arms {
            let MatchPattern::Any(parts) = &arm.pattern else { continue };
            for part in parts {
                self.reject_variant_of_other(part, &ty, Some(scrutinee))?;
            }
        }
        if self.is_tuple(&ty) || arms.iter().any(|arm| arm.pattern.is_deep() || self.asks_for_constant(&arm.pattern)) {
            return self.match_deep(value, arms, span);
        }
        if !matches!(ty, Type::Int | Type::U8 | Type::Narrow(_) | Type::Bool | Type::Str | Type::Enum(..)) {
            return Err(self
                .err("E0319", scrutinee.span, format!("cannot match on value of type '{ty}'"))
                .with_hint("match supports enum, int, u8, bool, str and tuples"));
        }
        let def = match &ty {
            Type::Enum(key, _) => self.find_enum_def_by_key(key).cloned(),
            _ => None,
        };
        let slot = self.alloc_anon_slot("__qed_match", ty.clone());
        let matched = TExpr { kind: TExprKind::LoadLocal(slot), ty, span };
        let mut checked = Vec::with_capacity(arms.len());
        let mut covered = HashSet::new();
        for arm in arms {
            if checked.last().is_some_and(|last: &Arm| last.cond.is_none()) {
                return Err(self.err("E0319", arm.span, "unreachable match arm after wildcard '_'"));
            }
            checked.push(match (&arm.pattern, &def) {
                (MatchPattern::Wildcard, _) => {
                    Arm { cond: None, body: self.check_block_stmts(&arm.body)?, span: arm.span }
                }
                (MatchPattern::Any(parts), Some(def)) if def.is_data => {
                    self.check_variant_arm(&matched, def, parts, arm, &mut covered)?
                }
                (MatchPattern::Any(parts), _) => self.check_value_arm(&matched, parts, arm, &mut covered)?,
            });
        }
        let has_wildcard = checked.last().is_some_and(|last| last.cond.is_none());
        if let Some(def) = def.as_ref().filter(|_| !has_wildcard) {
            self.check_all_variants(def, &covered, span)?;
        }
        let takes_rest = match &def {
            Some(def) => def.is_data && !def.can_be_empty(),
            None => matched.ty == Type::Bool && covered.len() == 2,
        };
        let mut stmts = vec![TStmt::StoreLocal { slot, value, span }];
        stmts.extend(chain(checked, &matched.ty, takes_rest, def.as_ref()));
        Ok(TStmt::Block(stmts))
    }

    fn check_all_variants(&self, def: &EnumDef, covered: &HashSet<i64>, span: Span) -> Result<(), CompileError> {
        let missing = def.variants.iter().filter(|(_, tag)| !covered.contains(tag));
        let missing: Vec<&str> = missing.map(|(name, _)| name.as_str()).collect();
        if missing.is_empty() {
            return Ok(());
        }
        let list = missing.join(", ");
        let message = format!("non-exhaustive match on enum '{}': missing variant(s): {list}", def.display_name);
        Err(self
            .err("E0319", span, message)
            .with_hint("handle all variants or add a wildcard arm `_ => { ... }`"))
    }

    /// `1 | 5..=9 => ...` on a number, a string, a `bool` or a plain enum.
    fn check_value_arm(
        &mut self,
        matched: &TExpr,
        parts: &[PatternPart],
        arm: &MatchArm,
        covered: &mut HashSet<i64>,
    ) -> Result<Arm, CompileError> {
        let mut cond = None;
        for part in parts {
            let span = part.value.span;
            let matched = TExpr { span: arm.span, ..matched.clone() };
            let value = self.check_pattern_value(&part.value, &matched.ty)?;
            let test = match &part.end {
                None => {
                    if let TExprKind::IntLit(_) | TExprKind::BoolLit(_) = value.kind {
                        let number = match value.kind {
                            TExprKind::IntLit(number) => number,
                            _ => matches!(value.kind, TExprKind::BoolLit(true)) as i64,
                        };
                        if !covered.insert(number) {
                            return Err(self.err("E0319", span, "an arm above already takes this value"));
                        }
                    }
                    compare(BinOp::Eq, matched, value)
                }
                Some(_) if !matched.ty.is_integer() => {
                    return Err(self.err("E0319", span, format!("a range cannot match '{}'", matched.ty)));
                }
                Some(end) => {
                    let end = self.check_pattern_value(end, &matched.ty)?;
                    let last = if part.inclusive { BinOp::Lte } else { BinOp::Lt };
                    if let (TExprKind::IntLit(first), TExprKind::IntLit(end)) = (&value.kind, &end.kind) {
                        let (first, end) = (matched.ty.number(*first), matched.ty.number(*end));
                        if first > end || first == end && !part.inclusive {
                            return Err(self.err("E0319", span, "this range is empty"));
                        }
                    }
                    let low = compare(BinOp::Gte, matched.clone(), value);
                    compare(BinOp::And, low, compare(last, matched, end))
                }
            };
            cond = Some(either(cond, test));
        }
        Ok(Arm { cond, body: self.check_block_stmts(&arm.body)?, span: arm.span })
    }

    pub(super) fn check_pattern_value(&mut self, pattern: &Expr, ty: &Type) -> Result<TExpr, CompileError> {
        let value = self.check_expr_expected(pattern, Some(ty))?;
        if value.ty != *ty {
            let message = format!("match pattern expects '{ty}', found '{}'", value.ty);
            let error = self.err("E0301", pattern.span, message);
            return Err(match &pattern.kind {
                ExprKind::Var(name) if self.is_constant_name(name) => error.with_hint(new_name(name)),
                _ => error,
            });
        }
        Ok(value)
    }

    /// `Some(K)` with a constant `K` compares the payload, as `(K, _)` does.
    fn asks_for_constant(&self, pattern: &MatchPattern) -> bool {
        let MatchPattern::Any(parts) = pattern else { return false };
        parts.iter().any(|part| self.constant_payload(&part.value).is_some())
    }

    /// `whole => ...` needs the matched value in one piece.
    fn names_whole(&self, pattern: &MatchPattern) -> bool {
        let MatchPattern::Any(parts) = pattern else { return false };
        let [PatternPart { value: Expr { kind: ExprKind::Var(name), .. }, end: None, inner: None, .. }] = parts.as_slice() else {
            return false;
        };
        name != "_" && !self.is_constant_name(name)
    }

    /// The constant in the place of a payload that would otherwise get a name.
    pub(super) fn constant_payload<'e>(&self, pattern: &'e Expr) -> Option<&'e Expr> {
        let ExprKind::MethodCall { args, .. } = &pattern.kind else { return None };
        let [payload @ Expr { kind: ExprKind::Var(name), .. }] = args.as_slice() else { return None };
        self.is_constant_name(name).then_some(payload)
    }

    /// `Shape.Circle(r) => ...` or `Shape.Dot | Shape.Empty => ...`.
    fn check_variant_arm(
        &mut self,
        matched: &TExpr,
        def: &EnumDef,
        parts: &[PatternPart],
        arm: &MatchArm,
        covered: &mut HashSet<i64>,
    ) -> Result<Arm, CompileError> {
        let field = |offset, ty: Type, span| TExpr {
            kind: TExprKind::FieldLoad { base: Box::new(matched.clone()), offset, field_ty: ty.clone() },
            ty,
            span,
        };
        let mut cond = None;
        let mut binding = None;
        for part in parts {
            let span = part.value.span;
            if part.end.is_some() {
                return Err(self.err("E0319", span, format!("a range cannot match '{}'", def.display_name)));
            }
            let (name, bound) = self.parse_data_enum_pattern(&part.value, def)?;
            let (tag, payload) = self.find_variant(def, &name, span)?;
            if !covered.insert(tag) {
                let message = format!("unreachable/duplicate match arm for variant '{name}'");
                return Err(self.err("E0319", arm.span, message));
            }
            let full = format!("{}.{name}", def.display_name);
            match (payload, bound.as_deref()) {
                (Some(_), None) => {
                    return Err(self.err("E0318", span, format!("variant pattern '{full}' requires a binding")));
                }
                (None, Some(bound)) if bound != "_" => {
                    return Err(self.err("E0318", span, format!("variant '{full}' has no payload to bind")));
                }
                (Some(_), Some(bound)) if bound != "_" && parts.len() > 1 => {
                    return Err(self
                        .err("E0318", span, "an arm with several variants cannot name a payload")
                        .with_hint(format!("write `{full}(_)`, or give the variant its own arm")));
                }
                (Some(ty), Some(bound)) if bound != "_" => binding = Some((bound.to_string(), ty, span)),
                _ => {}
            }
            let number = TExpr { kind: TExprKind::IntLit(tag), ty: Type::Int, span: arm.span };
            cond = Some(either(cond, compare(BinOp::Eq, field(0, Type::Int, arm.span), number)));
        }
        self.push_scope();
        let mut body = Vec::new();
        if let Some((name, ty, span)) = binding {
            let slot = self.declare_var(&name, ty.clone(), span)?;
            body.push(TStmt::StoreLocal { slot, value: field(8, ty, span), span });
        }
        let rest = self.check_block_stmts(&arm.body);
        self.pop_scope();
        body.extend(rest?);
        Ok(Arm { cond, body, span: arm.span })
    }

    /// The tag of a variant and the type of its payload.
    pub(super) fn find_variant(&self, def: &EnumDef, name: &str, span: Span) -> Result<(i64, Option<Type>), CompileError> {
        let Some(at) = def.variants.iter().position(|(n, _)| n == name) else {
            if def.is_interface {
                return Err(self.no_variants_error(def, span));
            }
            let known: Vec<&str> = def.variants.iter().map(|(n, _)| n.as_str()).collect();
            return Err(self
                .err("E0319", span, format!("enum '{}' has no variant '{name}'", def.display_name))
                .with_hint(format!("available variants: {}", known.join(", "))));
        };
        Ok((def.variants[at].1, def.payloads.get(at).cloned().flatten()))
    }

    pub(super) fn parse_data_enum_pattern(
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

    /// `Some(x)` on a value that is no enum with payloads. Checked as a value it
    /// would only say that `x` is unknown.
    pub(super) fn reject_variant_of_other(&self, part: &PatternPart, ty: &Type, scrutinee: Option<&Expr>) -> Result<(), CompileError> {
        if matches!(ty, Type::Enum(key, _) if self.find_enum_def_by_key(key).is_some_and(|def| def.is_data)) {
            return Ok(());
        }
        let (base, variant, args) = match &part.value.kind {
            ExprKind::FieldAccess { base, field } => (base, field, &[][..]),
            ExprKind::MethodCall { base, name, args, .. } => (base, name, args.as_slice()),
            _ => return Ok(()),
        };
        let ExprKind::Var(owner) = &base.kind else { return Ok(()) };
        let named = match args {
            [Expr { kind: ExprKind::Var(name), .. }] if !self.is_constant_name(name) => Some(name.as_str()),
            _ => None,
        };
        let is_known = matches!((owner.as_str(), variant.as_str()), ("Option", "Some" | "None") | ("Result", "Ok" | "Err"));
        let is_new = named.is_some_and(|name| self.lookup_var(name).is_none());
        if self.lookup_var(owner).is_some() || !(is_known || is_new || part.inner.is_some()) {
            return Ok(());
        }
        let prefix = if is_known { String::new() } else { format!("{owner}.") };
        let inside = match (named, &part.inner) {
            (Some(name), _) => format!("({name})"),
            (None, None) if args.is_empty() => String::new(),
            _ => "(...)".to_string(),
        };
        let message = format!("'{prefix}{variant}{inside}' is a pattern for '{owner}', but this value has the type '{ty}'");
        let name = named.filter(|name| *name != "_").unwrap_or("value");
        let hint = match scrutinee.map(|value| &value.kind) {
            _ if *ty == Type::Void => "the call returns nothing that could be matched".to_string(),
            Some(ExprKind::MethodCall { name: method, .. }) if method == "pop" => {
                format!("'pop' gives the element itself; check the length first: `while v.len > 0 {{ let {name} = v.pop(); ... }}`")
            }
            _ => format!("the value is there in any case, so no pattern is needed: `let {name} = ...;`"),
        };
        Err(self.err("E0319", part.value.span, message).with_hint(hint))
    }
}

pub(super) fn compare(op: BinOp, lhs: TExpr, rhs: TExpr) -> TExpr {
    let span = lhs.span;
    let kind = TExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), check_div_zero: false };
    TExpr { kind, ty: Type::Bool, span }
}

pub(super) fn either(first: Option<TExpr>, second: TExpr) -> TExpr {
    match first {
        Some(first) => compare(BinOp::Or, first, second),
        None => second,
    }
}

/// The arms as `if`s, from the last to the first. `takes_rest` says that the
/// last arm needs no check, because the others handle everything else.
fn chain(arms: Vec<Arm>, ty: &Type, takes_rest: bool, def: Option<&EnumDef>) -> Vec<TStmt> {
    let mut chain: Option<Vec<TStmt>> = None;
    for Arm { cond, body, span } in arms.into_iter().rev() {
        chain = Some(match cond {
            None => body,
            Some(_) if takes_rest && chain.is_none() => body,
            Some(cond) if def.is_some() && chain.is_none() => {
                // The arms above handle all other variants. The prover drops the
                // check unless the value may be none of them.
                let message = match def.is_some_and(|def| def.is_interface) {
                    true => format!("this value of '{ty}' is empty: nothing was stored in it yet"),
                    false => format!("match on '{ty}' got a value that is not one of its variants"),
                };
                let guard = TStmt::Prove {
                    cond,
                    raw_text: String::new(),
                    message: None,
                    runtime_failure: Some(message),
                    relies_on: vec![vec![ty.clone()]],
                    span,
                    emit_runtime_check: false,
                };
                std::iter::once(guard).chain(body).collect()
            }
            Some(cond) => vec![TStmt::If { cond, then_body: body, else_body: chain, span }],
        });
    }
    chain.unwrap_or_default()
}
