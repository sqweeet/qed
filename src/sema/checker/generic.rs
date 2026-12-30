//! Calls of generic functions, and `new` of generic structs, that leave their
//! type arguments out. See `infer.rs`.
use crate::diagnostics::{CompileError, Span};
use crate::sema::infer::{Bindings, Place, Request};
use crate::sema::ir::*;
use crate::syntax::ast::*;

use super::FnChecker;

/// Only stops the check of this function. The next round has the answer.
pub(super) const PENDING: &str = "E0322";

impl<'a> FnChecker<'a> {
    /// The generic function that `expr` calls without type arguments.
    fn generic_callee(&self, expr: &'_ Expr) -> Option<(usize, &'a FunctionDecl)> {
        let (module, name) = match &expr.kind {
            ExprKind::Call { module, name, type_args, .. } if type_args.is_empty() => {
                if module.is_none() && self.lookup_var(name).is_some() {
                    return None;
                }
                let own = || {
                    let imported = self.module.imported_symbols.get(name).map(|(id, _)| *id);
                    let is_own = self.generics.functions.contains_key(&(self.module.id, name.clone()));
                    if is_own { self.module.id } else { imported.unwrap_or(self.module.id) }
                };
                (module.as_ref().map_or_else(|| Some(own()), |alias| self.module_of(alias))?, name)
            }
            ExprKind::MethodCall { base, name, type_args, .. } if type_args.is_empty() => {
                let ExprKind::Var(alias) = &base.kind else { return None };
                if self.lookup_var(alias).is_some() {
                    return None;
                }
                (self.module_of(alias)?, name)
            }
            _ => return None,
        };
        self.generics.functions.get(&(module, name.clone())).map(|f| (module, f))
    }

    pub(super) fn module_of(&self, alias: &str) -> Option<usize> {
        let lowered = alias.strip_prefix("__m").and_then(|id| id.parse().ok());
        lowered.or_else(|| self.module.imports.get(alias).copied())
    }

    /// Finds the type arguments of a generic call, if `expr` is one.
    pub(super) fn check_generic(
        &mut self,
        expr: &Expr,
        expected: Option<&Type>,
    ) -> Result<Option<TExpr>, CompileError> {
        let Some((module, function)) = self.generic_callee(expr) else { return Ok(None) };
        let (ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. }) = &expr.kind else { return Ok(None) };
        let (name, span) = (&function.name, expr.span);
        let defaults = function.params.iter().filter(|p| p.default.is_some()).count();
        let place = function.has_place() as usize;
        let (most, optional) = (function.params.len() - place, defaults - place);
        self.check_arg_count(&format!("function '{name}'"), args.len(), most, optional, false, span)?;
        let mut known = Bindings::new(self.generics, &function.type_params);
        // Numbers and `null` go last, because they fit more than one type.
        let mut open = Vec::new();
        let mut unknown = Vec::new();
        let (plain, flexible): (Vec<_>, Vec<_>) = args.iter().zip(&function.params).partition(|(arg, _)| !is_flexible(arg));
        for (arg, param) in plain.into_iter().chain(flexible) {
            // The call will give it the type of the parameter.
            let is_number = matches!(arg.kind, ExprKind::IntLit(_) | ExprKind::FloatLit(_));
            if is_flexible(arg) && !is_number && !known.needs(&param.ty) {
                continue;
            }
            match self.check_expr(arg) {
                Ok(value) if is_open(&value) => open.push((param, value)),
                Ok(value) => known.learn(&param.ty, &value.ty),
                // It may need the type of the parameter, like `Option.None`.
                Err(error) => unknown.push((param, error)),
            }
        }
        if let Some((_, error)) = unknown.into_iter().find(|(param, _)| known.needs(&param.ty)) {
            return Err(error);
        }
        let mut hinted = known.clone();
        if let Some(expected) = expected.filter(|_| known.missing().is_some()) {
            hinted.learn(&function.return_type, expected);
        }
        for (param, _) in open.iter().filter(|(_, value)| value.ty == Type::Float) {
            // Only an `f32` takes the literal as well.
            if hinted.apply(self.module.id, &param.ty) != Some(Type::F32) {
                known.learn(&param.ty, &Type::Float);
            }
        }
        if let Some(expected) = expected.filter(|_| known.missing().is_some()) {
            known.learn(&function.return_type, expected);
        }
        for (param, value) in open {
            if known.needs(&param.ty) && value.ty != Type::Null {
                known.learn(&param.ty, &value.ty);
            }
        }
        self.request(&known, name, &function.type_params, span)?;
        let Some(ty) = known.apply(module, &function.return_type) else {
            return Err(self.err(PENDING, span, "the generic call is not expanded yet"));
        };
        let ty = self.with_enums(ty);
        let slot = self.alloc_anon_slot("__qed_generic", ty.clone());
        Ok(Some(TExpr { kind: TExprKind::LoadLocal(slot), ty, span }))
    }

    /// During the expansion an enum is written like a struct, see `to_source`.
    fn with_enums(&self, ty: Type) -> Type {
        match ty {
            Type::Pointer(inner) => Type::Pointer(Box::new(self.with_enums(*inner))),
            Type::Slice(inner) => Type::Slice(Box::new(self.with_enums(*inner))),
            Type::Struct(Some(module), name) => match self.find_enum_def_by_key(&format!("{module}::{name}")) {
                Some(def) => Type::Enum(def.canonical_key.clone(), def.display_name.clone()),
                None => Type::Struct(Some(module), name),
            },
            other => other,
        }
    }

    /// `new Pair { a: 1, b: "x" }` for `new Pair<int, str> { ... }`.
    pub(super) fn check_generic_struct(
        &mut self,
        expr: &Expr,
        expected: Option<&Type>,
    ) -> Result<(), CompileError> {
        let ExprKind::NewStruct { module, name, type_args, fields, is_heap } = &expr.kind else { return Ok(()) };
        if !type_args.is_empty() {
            return Ok(());
        }
        let imported = self.module.imported_symbols.get(name).map(|(id, _)| *id);
        let places = match module {
            Some(alias) => [self.module_of(alias), None],
            None => [Some(self.module.id), imported],
        };
        let find = |id: usize| self.generics.structs.get(&(id, name.clone()));
        let Some(template) = places.into_iter().flatten().find_map(find) else { return Ok(()) };
        let mut known = Bindings::new(self.generics, &template.type_params);
        if let Some(expected) = expected {
            let whole = template.type_params.iter().map(|p| Type::Struct(None, p.clone())).collect();
            let whole = Type::Generic(None, name.clone(), whole);
            known.learn(&if *is_heap { Type::Pointer(Box::new(whole)) } else { whole }, expected);
        }
        let mut open = Vec::new();
        let (plain, flexible): (Vec<_>, Vec<_>) = fields.iter().partition(|(_, value, _)| !is_flexible(value));
        for (field, value, _) in plain.into_iter().chain(flexible) {
            let Some(field) = template.fields.iter().find(|f| f.name == *field) else { continue };
            if !known.needs(&field.ty) {
                continue;
            }
            let value = self.check_expr(value)?;
            if is_open(&value) {
                open.push((field, value));
            } else {
                known.learn(&field.ty, &value.ty);
            }
        }
        for (field, _) in open.iter().filter(|(_, value)| value.ty == Type::Float) {
            if known.apply(self.module.id, &field.ty) != Some(Type::F32) {
                known.learn(&field.ty, &Type::Float);
            }
        }
        for (field, value) in open {
            if known.needs(&field.ty) && value.ty != Type::Null {
                known.learn(&field.ty, &value.ty);
            }
        }
        self.request(&known, name, &template.type_params, expr.span)?;
        Err(self.err(PENDING, expr.span, "the generic struct is not expanded yet"))
    }

    /// `Option.Some(1)` without a type from the context.
    pub(super) fn check_generic_variant(
        &mut self,
        name: &str,
        variant: &str,
        payload: Option<&Expr>,
        span: Span,
    ) -> Result<(), CompileError> {
        let imported = self.module.imported_symbols.get(name).map(|(id, _)| *id);
        let find = |id: usize| self.generics.enums.get(&(id, name.to_string()));
        let Some(template) = find(self.module.id).or_else(|| find(imported?)) else { return Ok(()) };
        let mut known = Bindings::new(self.generics, &template.type_params);
        let Some(found) = template.variants.iter().find(|v| v.name == variant) else {
            let names: Vec<&str> = template.variants.iter().map(|v| v.name.as_str()).collect();
            return Err(self
                .err("E0313", span, format!("enum '{name}' has no variant '{variant}'"))
                .with_hint(format!("available variants: {}", names.join(", "))));
        };
        if let (Some(declared), Some(payload)) = (&found.payload, payload) {
            known.learn(declared, &self.check_expr(payload)?.ty);
        }
        if let Some(param) = known.missing() {
            let list = template.type_params.join(", ");
            return Err(self
                .err("E0322", span, format!("cannot tell the type '{param}' of '{name}<{list}>' from '{name}.{variant}'"))
                .with_hint(format!("give the variable a type: `let x: {name}<...> = ...;`")));
        }
        self.request(&known, name, &template.type_params, span)?;
        Err(self.err(PENDING, span, "the generic enum is not expanded yet"))
    }

    fn request(&self, known: &Bindings, name: &str, params: &[String], span: Span) -> Result<(), CompileError> {
        let list = params.join(", ");
        if let Some((param, a, b)) = &known.conflict {
            return Err(self
                .err("E0322", span, format!("the arguments of '{name}<{list}>' want '{param}' to be both '{a}' and '{b}'"))
                .with_hint("convert one of them with `as`, or name the type yourself"));
        }
        let tuple = name.starts_with(TUPLE);
        if tuple && known.found.values().any(|ty| *ty == Type::Void) {
            return Err(self
                .err("E0301", span, "a member of a tuple cannot have type 'void'")
                .with_hint("this function returns nothing: call it in a statement of its own"));
        }
        if let Some(param) = known.missing() {
            if tuple {
                return Err(self
                    .err("E0322", span, "cannot tell the types of the members of this tuple")
                    .with_hint("give the variable a type: `let x: (..., ...) = ...;`"));
            }
            return Err(self
                .err("E0322", span, format!("cannot tell the type '{param}' of '{name}<{list}>' from this call"))
                .with_hint(format!("name it: `{name}<int>(...)`, or give the variable a type")));
        }
        self.generics.requests.borrow_mut().push(Request {
            place: Place { module: self.module.id, function: self.function.clone(), start: span.start },
            span,
            name: name.to_string(),
            args: params.iter().map(|p| known.found[p].clone()).collect(),
        });
        Ok(())
    }
}

/// Do literals in this expression take their type from the context, as in
/// `Option.Some(5)` or `(1, 0.5)`? The other arguments of a call go first.
fn is_flexible(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::IntLit(_) | ExprKind::FloatLit(_) => true,
        ExprKind::Unary { expr, .. } => is_flexible(expr),
        ExprKind::Binary { lhs, rhs, .. } => is_flexible(lhs) && is_flexible(rhs),
        ExprKind::ArrayLit { elems } => elems.iter().any(is_flexible),
        ExprKind::NewStruct { fields, type_args, .. } => {
            type_args.is_empty() && fields.iter().any(|(_, value, _)| is_flexible(value))
        }
        ExprKind::MethodCall { base, args, .. } => matches!(base.kind, ExprKind::Var(_)) && args.iter().any(is_flexible),
        ExprKind::Call { args, .. } => args.iter().any(is_flexible),
        ExprKind::Value(stmt) => yields_flexible(stmt),
        _ => false,
    }
}

fn yields_flexible(stmt: &Stmt) -> bool {
    let block = |block: &Block| block.stmts.last().is_some_and(yields_flexible);
    match stmt {
        Stmt::Yield { value, .. } => is_flexible(value),
        Stmt::If { then_block, else_branch, .. } => {
            block(then_block)
                || match else_branch {
                    Some(ElseBranch::Else(other)) => block(other),
                    Some(ElseBranch::ElseIf(other)) => yields_flexible(other),
                    None => false,
                }
        }
        Stmt::Match { arms, .. } => arms.iter().any(|arm| block(&arm.body)),
        _ => false,
    }
}

/// The value fits more than one type.
fn is_open(value: &TExpr) -> bool {
    match &value.kind {
        TExprKind::IntLit(_) => value.ty == Type::Int,
        TExprKind::FloatLit(_) => value.ty == Type::Float,
        TExprKind::Unary { op: UnaryOp::Neg, expr } => is_open(expr),
        _ => value.ty == Type::Null,
    }
}
