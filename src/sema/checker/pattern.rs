//! `match` whose patterns look inside: tuples, and payloads that have a
//! pattern of their own, like `(0, Some(x))` or `Ok((a, _))`.
//!
//! A pattern becomes a condition on places, and variables that take their
//! values from the same places. Patterns that only look at one value go through
//! `matching.rs`.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::*;
use crate::syntax::ast::*;

use super::matching::{compare, either};
use super::FnChecker;

/// A checked pattern.
#[derive(Clone)]
enum Pat {
    /// `_`, or a name for the value.
    Any(Option<(String, Span)>),
    Tuple(Vec<Pat>),
    Variant { tag: i64, payload: Option<Box<Pat>> },
    Value(TExpr),
    Range { first: TExpr, last: BinOp, end: TExpr },
    Or(Vec<Pat>),
}

const NONE: Pat = Pat::Any(None);

/// Where a matched value is. The parts of `match (a, b)` stay where they are.
#[derive(Clone)]
enum Place {
    At(TExpr),
    Parts(Vec<TExpr>),
}

impl Pat {
    fn has_names(&self) -> bool {
        match self {
            Pat::Any(name) => name.is_some(),
            Pat::Tuple(parts) | Pat::Or(parts) => parts.iter().any(Pat::has_names),
            Pat::Variant { payload, .. } => payload.as_ref().is_some_and(|p| p.has_names()),
            Pat::Value(_) | Pat::Range { .. } => false,
        }
    }

    /// The number that a constant pattern stands for.
    fn number(&self) -> Option<i64> {
        let Pat::Value(value) = self else { return None };
        match value.kind {
            TExprKind::IntLit(number) => Some(number),
            TExprKind::BoolLit(truth) => Some(truth as i64),
            _ => None,
        }
    }
}

fn load(base: &TExpr, offset: usize, ty: &Type) -> TExpr {
    let kind = TExprKind::FieldLoad { base: Box::new(base.clone()), offset, field_ty: ty.clone() };
    TExpr { kind, ty: ty.clone(), span: base.span }
}

fn number(value: i64, span: Span) -> TExpr {
    TExpr { kind: TExprKind::IntLit(value), ty: Type::Int, span }
}

impl FnChecker<'_> {
    pub(super) fn is_tuple(&self, ty: &Type) -> bool {
        self.tuple_parts(ty).is_some()
    }

    /// The members of a tuple and their places.
    pub(super) fn tuple_parts(&self, ty: &Type) -> Option<Vec<(Type, usize)>> {
        let Type::Struct(Some(module), name) = ty else { return None };
        if !name.starts_with(TUPLE) {
            return None;
        }
        let layout = self.struct_layouts.get(&format!("{module}::{name}"))?;
        Some(layout.fields.iter().map(|(_, ty, at)| (ty.clone(), *at)).collect())
    }

    /// `match (a, b) { ... }` without a tuple in between: `a` and `b` stay
    /// where they are.
    pub(super) fn match_parts(&mut self, scrutinee: &Expr, arms: &[MatchArm], span: Span) -> Result<TStmt, CompileError> {
        let ExprKind::NewStruct { fields, .. } = &scrutinee.kind else { unreachable!("called for a tuple") };
        let mut stmts = Vec::new();
        let mut places = Vec::new();
        for (_, value, _) in fields {
            let value = self.check_expr(value)?;
            if matches!(value.ty, Type::Void | Type::Null) {
                return Err(self.err("E0319", value.span, format!("cannot match on value of type '{}'", value.ty)));
            }
            let slot = self.matched_slot(&value.ty);
            places.push(TExpr { kind: TExprKind::LoadLocal(slot), ty: value.ty.clone(), span });
            stmts.push(TStmt::StoreLocal { slot, value, span });
        }
        let types: Vec<Type> = places.iter().map(|p| p.ty.clone()).collect();
        let shape = Shape::Parts(types);
        stmts.extend(self.check_arms(&Place::Parts(places), &shape, arms, span)?);
        Ok(TStmt::Block(stmts))
    }

    pub(super) fn match_deep(&mut self, value: TExpr, arms: &[MatchArm], span: Span) -> Result<TStmt, CompileError> {
        let slot = self.matched_slot(&value.ty);
        let place = TExpr { kind: TExprKind::LoadLocal(slot), ty: value.ty.clone(), span };
        let shape = Shape::Of(value.ty.clone());
        let mut stmts = vec![TStmt::StoreLocal { slot, value, span }];
        stmts.extend(self.check_arms(&Place::At(place), &shape, arms, span)?);
        Ok(TStmt::Block(stmts))
    }

    /// The memory pass moves the parts out of these variables if they own them.
    fn matched_slot(&mut self, ty: &Type) -> usize {
        let name = if self.is_tuple(ty) { format!("{TUPLE_VAR}match") } else { "__match".to_string() };
        self.alloc_anon_slot(&name, ty.clone())
    }

    fn check_arms(&mut self, place: &Place, shape: &Shape, arms: &[MatchArm], span: Span) -> Result<Vec<TStmt>, CompileError> {
        let mut rows: Vec<Vec<Pat>> = Vec::new();
        let mut checked = Vec::new();
        for arm in arms {
            let pattern = self.check_pattern(&arm.pattern, shape, arm.span)?;
            let row = vec![pattern.clone()];
            if self.missing(&rows, std::slice::from_ref(shape), &row).is_none() {
                return Err(self
                    .err("E0319", arm.span, "unreachable match arm: the arms above take all of its values")
                    .with_hint("remove this arm, or move it up"));
            }
            rows.push(row);
            self.push_scope();
            let mut body = Vec::new();
            let rest = match self.bind(place, &pattern, &mut body) {
                Ok(()) => self.check_block_stmts(&arm.body),
                Err(error) => Err(error),
            };
            self.pop_scope();
            body.extend(rest?);
            checked.push((self.condition(place, &pattern), body, arm.span));
        }
        if let Some(missing) = self.missing(&rows, std::slice::from_ref(shape), &[NONE]) {
            return Err(self
                .err("E0319", span, format!("non-exhaustive match: nothing takes '{}'", missing[0]))
                .with_hint("handle all values or add a wildcard arm `_ => { ... }`"));
        }
        let mut chain: Option<Vec<TStmt>> = None;
        for (cond, body, span) in checked.into_iter().rev() {
            chain = Some(match (cond, chain) {
                (None, _) => body,
                // The arms above take everything else, unless a cast made an
                // enum out of a number that none of its variants has.
                (Some(cond), None) if self.tests_plain_enum(&cond) => {
                    let guard = TStmt::Prove {
                        cond,
                        raw_text: String::new(),
                        message: None,
                        runtime_failure: Some("match got a value that is not one of the variants of its enum".to_string()),
                        span,
                        emit_runtime_check: false,
                    };
                    std::iter::once(guard).chain(body).collect()
                }
                (Some(_), None) => body,
                (Some(cond), chain) => vec![TStmt::If { cond, then_body: body, else_body: chain, span }],
            });
        }
        Ok(chain.unwrap_or_default())
    }

    fn tests_plain_enum(&self, cond: &TExpr) -> bool {
        match &cond.kind {
            TExprKind::Binary { lhs, rhs, .. } => self.tests_plain_enum(lhs) || self.tests_plain_enum(rhs),
            _ => matches!(cond.ty, Type::Enum(..)),
        }
    }

    fn check_pattern(&mut self, pattern: &MatchPattern, shape: &Shape, span: Span) -> Result<Pat, CompileError> {
        let MatchPattern::Any(parts) = pattern else { return Ok(NONE) };
        let mut out = Vec::with_capacity(parts.len());
        for part in parts {
            let checked = self.check_part(part, shape)?;
            if parts.len() > 1 && checked.has_names() {
                return Err(self
                    .err("E0318", part.value.span, "a pattern with several alternatives cannot name a value")
                    .with_hint("write `_` for the value, or give the alternative its own arm"));
            }
            out.push(checked);
        }
        debug_assert!(!out.is_empty(), "a pattern at {span:?}");
        Ok(if out.len() == 1 { out.remove(0) } else { Pat::Or(out) })
    }

    fn check_part(&mut self, part: &PatternPart, shape: &Shape) -> Result<Pat, CompileError> {
        let span = part.value.span;
        if let Some(Inner::Tuple(inner)) = &part.inner {
            let types = match shape {
                Shape::Parts(types) => Some(types.clone()),
                Shape::Of(ty) => self.tuple_parts(ty).map(|parts| parts.into_iter().map(|(ty, _)| ty).collect()),
            };
            let Some(types) = types else {
                return Err(self
                    .err("E0319", span, format!("the pattern of a tuple cannot match '{shape}'"))
                    .with_hint("write one name or one value for the whole"));
            };
            if types.len() != inner.len() {
                return Err(self.wrong_count(inner.len(), types.len(), &shape.to_string(), span));
            }
            let parts = inner.iter().zip(types).map(|(p, ty)| self.check_pattern(p, &Shape::Of(ty), span));
            return Ok(Pat::Tuple(parts.collect::<Result<_, _>>()?));
        }
        if let Shape::Of(ty) = shape {
            self.reject_variant_of_other(part, ty, None)?;
        }
        if let (ExprKind::Var(name), None, None) = (&part.value.kind, &part.end, &part.inner) {
            if !self.is_constant_name(name) {
                return Ok(Pat::Any((name != "_").then(|| (name.clone(), span))));
            }
        }
        let Shape::Of(ty) = shape else {
            return Err(self
                .err("E0319", span, format!("this pattern cannot match '{shape}'"))
                .with_hint("write one pattern for every member: `(1, _)`"));
        };
        let def = match ty {
            Type::Enum(key, _) => self.find_enum_def_by_key(key).cloned(),
            _ => None,
        };
        match def {
            Some(def) if def.is_data => return self.check_variant(part, &def),
            _ if part.inner.is_some() => {
                return Err(self.err("E0319", span, format!("the pattern of a variant cannot match '{ty}'")));
            }
            Some(_) => {}
            None if ty.is_integer() || matches!(ty, Type::Bool | Type::Str) => {}
            None => {
                return Err(self
                    .err("E0319", span, format!("a value of type '{ty}' has no pattern"))
                    .with_hint("give it a name, or write `_`"));
            }
        }
        let value = self.check_pattern_value(&part.value, ty)?;
        let Some(end) = &part.end else { return Ok(Pat::Value(value)) };
        if !ty.is_integer() {
            return Err(self.err("E0319", span, format!("a range cannot match '{ty}'")));
        }
        let end = self.check_pattern_value(end, ty)?;
        if let (TExprKind::IntLit(first), TExprKind::IntLit(last)) = (&value.kind, &end.kind) {
            if first > last || first == last && !part.inclusive {
                return Err(self.err("E0319", span, "this range is empty"));
            }
        }
        Ok(Pat::Range { first: value, last: if part.inclusive { BinOp::Lte } else { BinOp::Lt }, end })
    }

    fn check_variant(&mut self, part: &PatternPart, def: &EnumDef) -> Result<Pat, CompileError> {
        let span = part.value.span;
        if part.end.is_some() {
            return Err(self.err("E0319", span, format!("a range cannot match '{}'", def.display_name)));
        }
        let (name, bound) = self.parse_data_enum_pattern(&part.value, def)?;
        let (tag, payload) = self.find_variant(def, &name, span)?;
        let full = format!("{}.{name}", def.display_name);
        let inner = match (&part.inner, bound) {
            (Some(Inner::Payload(inner)), _) => Some(match &payload {
                Some(ty) => self.check_pattern(inner, &Shape::Of(ty.clone()), span)?,
                None => NONE,
            }),
            (_, Some(name)) => Some(Pat::Any((name != "_").then_some((name, span)))),
            _ => None,
        };
        match (&payload, &inner) {
            (Some(_), None) => Err(self.err("E0318", span, format!("variant pattern '{full}' requires a binding"))),
            (None, Some(inner)) if part.inner.is_some() || inner.has_names() => {
                Err(self.err("E0318", span, format!("variant '{full}' has no payload to bind")))
            }
            (None, _) => Ok(Pat::Variant { tag, payload: None }),
            (Some(_), _) => Ok(Pat::Variant { tag, payload: inner.map(Box::new) }),
        }
    }

    /// A name in a pattern is new, unless the module has such a constant.
    fn is_constant_name(&self, name: &str) -> bool {
        self.consts.contains_key(&(self.module.id, name.to_string()))
            || self.module.imported_symbols.get(name).is_some_and(|(id, _)| self.consts.contains_key(&(*id, name.to_string())))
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

    pub(super) fn wrong_count(&self, wanted: usize, count: usize, whole: &str, span: Span) -> CompileError {
        self.err("E0313", span, format!("this pattern has {wanted} parts, but '{whole}' has {count}"))
            .with_hint("write one pattern for every member, `_` skips one")
    }

    /// No condition means that the pattern takes everything.
    fn condition(&self, place: &Place, pattern: &Pat) -> Option<TExpr> {
        let both = |first: Option<TExpr>, second: Option<TExpr>| match (first, second) {
            (Some(first), Some(second)) => Some(compare(BinOp::And, first, second)),
            (first, second) => first.or(second),
        };
        match (pattern, place) {
            (Pat::Any(_), _) => None,
            (Pat::Or(parts), _) => {
                let mut cond = None;
                for part in parts {
                    cond = Some(either(cond, self.condition(place, part)?));
                }
                cond
            }
            (Pat::Tuple(parts), _) => {
                let places = self.parts_of(place);
                let conds = parts.iter().zip(places).map(|(p, at)| self.condition(&Place::At(at), p));
                conds.fold(None, both)
            }
            (_, Place::Parts(_)) => unreachable!("only the pattern of a tuple fits"),
            (Pat::Variant { tag, payload }, Place::At(at)) => {
                let test = compare(BinOp::Eq, load(at, 0, &Type::Int), number(*tag, at.span));
                let inner = payload.as_ref().and_then(|p| self.condition(&Place::At(self.payload_of(at, *tag)), p));
                both(Some(test), inner)
            }
            (Pat::Value(value), Place::At(at)) => Some(compare(BinOp::Eq, at.clone(), value.clone())),
            (Pat::Range { first, last, end }, Place::At(at)) => {
                let low = compare(BinOp::Gte, at.clone(), first.clone());
                Some(compare(BinOp::And, low, compare(*last, at.clone(), end.clone())))
            }
        }
    }

    fn parts_of(&self, place: &Place) -> Vec<TExpr> {
        match place {
            Place::Parts(parts) => parts.clone(),
            Place::At(at) => {
                let parts = self.tuple_parts(&at.ty).expect("the pattern was checked against a tuple");
                parts.iter().map(|(ty, offset)| load(at, *offset, ty)).collect()
            }
        }
    }

    fn payload_of(&self, at: &TExpr, tag: i64) -> TExpr {
        let ty = self.payload_type(&at.ty, tag).expect("the pattern was checked against this variant");
        load(at, 8, &ty)
    }

    fn payload_type(&self, ty: &Type, tag: i64) -> Option<Type> {
        let Type::Enum(key, _) = ty else { return None };
        let def = self.find_enum_def_by_key(key)?;
        let at = def.variants.iter().position(|(_, t)| *t == tag)?;
        def.payloads.get(at).cloned().flatten()
    }

    /// Fills the variables of the pattern. A part that owns memory moves from
    /// variable to variable on the way, so each of them is taken apart once.
    fn bind(&mut self, place: &Place, pattern: &Pat, out: &mut Vec<TStmt>) -> Result<(), CompileError> {
        if !pattern.has_names() {
            return Ok(());
        }
        if let (Pat::Any(Some((name, span))), Place::At(at)) = (pattern, place) {
            self.ensure_by_value(&at.ty, *span)?;
            let slot = self.declare_var(name, at.ty.clone(), *span)?;
            let value = TExpr { span: *span, ..at.clone() };
            out.push(TStmt::StoreLocal { slot, value, span: *span });
            return Ok(());
        }
        let place = match place {
            Place::At(at) if !matches!(at.kind, TExprKind::LoadLocal(_)) => {
                let slot = self.matched_slot(&at.ty);
                out.push(TStmt::StoreLocal { slot, value: at.clone(), span: at.span });
                Place::At(TExpr { kind: TExprKind::LoadLocal(slot), ..at.clone() })
            }
            place => place.clone(),
        };
        match (pattern, &place) {
            (Pat::Tuple(parts), _) => {
                for (part, at) in parts.iter().zip(self.parts_of(&place)) {
                    self.bind(&Place::At(at), part, out)?;
                }
            }
            (Pat::Variant { tag, payload: Some(payload) }, Place::At(at)) => {
                let inner = self.payload_of(at, *tag);
                self.bind(&Place::At(inner), payload, out)?;
            }
            _ => unreachable!("alternatives and values have no names"),
        }
        Ok(())
    }

    /// A value that `wanted` takes and no row does, one text for each column.
    fn missing(&self, rows: &[Vec<Pat>], shapes: &[Shape], wanted: &[Pat]) -> Option<Vec<String>> {
        let Some(shape) = shapes.first() else { return rows.is_empty().then(Vec::new) };
        let (rest, others) = (&shapes[1..], &wanted[1..]);
        if let Pat::Or(parts) = &wanted[0] {
            let with = |part: &Pat| [std::slice::from_ref(part), others].concat();
            return parts.iter().find_map(|part| self.missing(rows, shapes, &with(part)));
        }
        let mut flat = Vec::new();
        rows.iter().for_each(|row| spread(row, &mut flat));
        // Every value of the column by its number, with the types of its parts.
        let cases: Option<Vec<(i64, String, Vec<Shape>)>> = match shape {
            Shape::Parts(types) => Some(vec![(0, String::new(), types.iter().cloned().map(Shape::Of).collect())]),
            Shape::Of(Type::Bool) => Some(vec![(0, "false".into(), vec![]), (1, "true".into(), vec![])]),
            Shape::Of(ty @ Type::Enum(key, _)) => self.find_enum_def_by_key(key).map(|def| {
                let case = |(name, tag): &(String, i64)| {
                    (*tag, name.clone(), self.payload_type(ty, *tag).into_iter().map(Shape::Of).collect())
                };
                def.variants.iter().map(case).collect()
            }),
            Shape::Of(ty) => self
                .tuple_parts(ty)
                .map(|parts| vec![(0, String::new(), parts.into_iter().map(|(ty, _)| Shape::Of(ty)).collect())]),
        };
        let Some(cases) = cases else {
            // Numbers and text: the same constant, or a pattern for all.
            let is_same = |row: &Pat| match (row, &wanted[0]) {
                (Pat::Any(_), _) => true,
                (Pat::Value(TExpr { kind: TExprKind::StrLit(a), .. }), Pat::Value(TExpr { kind: TExprKind::StrLit(b), .. })) => a == b,
                (row, wanted) => row.number().is_some() && row.number() == wanted.number(),
            };
            let rows: Vec<_> = flat.iter().filter(|row| is_same(&row[0])).map(|row| row[1..].to_vec()).collect();
            let mut found = self.missing(&rows, rest, others)?;
            found.insert(0, "_".to_string());
            return Some(found);
        };
        for (tag, name, parts) in cases {
            let Some(first) = narrow(&wanted[0], tag, parts.len()) else { continue };
            let rows: Vec<_> =
                flat.iter().filter_map(|row| Some([narrow(&row[0], tag, parts.len())?, row[1..].to_vec()].concat())).collect();
            let shapes = [&parts[..], rest].concat();
            if let Some(mut found) = self.missing(&rows, &shapes, &[&first[..], others].concat()) {
                let after = found.split_off(parts.len());
                let text = if parts.is_empty() { name } else { format!("{name}({})", found.join(", ")) };
                return Some(std::iter::once(text).chain(after).collect());
            }
        }
        None
    }
}

/// The type of a matched value, or the types of values that only stand next to
/// each other.
#[derive(Clone)]
enum Shape {
    Of(Type),
    Parts(Vec<Type>),
}

impl std::fmt::Display for Shape {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Shape::Of(ty) => write!(f, "{ty}"),
            Shape::Parts(types) => {
                write!(f, "({})", types.iter().map(Type::to_string).collect::<Vec<_>>().join(", "))
            }
        }
    }
}

pub(super) fn is_tuple_literal(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::NewStruct { name, is_heap: false, .. } if name.starts_with(TUPLE))
}

/// One row for each alternative in the first column.
fn spread(row: &[Pat], out: &mut Vec<Vec<Pat>>) {
    match &row[0] {
        Pat::Or(parts) => parts.iter().for_each(|part| spread(&[std::slice::from_ref(part), &row[1..]].concat(), out)),
        _ => out.push(row.to_vec()),
    }
}

/// The parts of the pattern for values of this case, or None if it takes none.
fn narrow(pattern: &Pat, tag: i64, count: usize) -> Option<Vec<Pat>> {
    match pattern {
        Pat::Any(_) => Some(vec![NONE; count]),
        Pat::Tuple(parts) => Some(parts.clone()),
        Pat::Variant { tag: own, payload } if *own == tag => Some(payload.iter().map(|p| (**p).clone()).collect()),
        Pat::Value(_) if pattern.number() == Some(tag) => Some(Vec::new()),
        _ => None,
    }
}
