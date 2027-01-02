//! Expressions that need statements: `if` and `match` with a value, and `e?`.
//!
//! The statements wait in `setups` under the slot that receives the value, and
//! the expression becomes a `Move` of that slot. `lift.rs` puts the statements
//! in front of the one that uses the value, so later passes see nothing new.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::*;
use crate::syntax::ast::*;

use super::FnChecker;

/// Where the branches of a value put their results.
pub(in crate::sema) struct Target {
    slot: usize,
    /// The type of the first branch that is not `null`.
    ty: Option<Type>,
    expected: Option<Type>,
    /// Scopes from here on end with the branch.
    depth: usize,
}

impl FnChecker<'_> {
    pub(super) fn check_value(&mut self, stmt: &Stmt, expected: Option<&Type>, span: Span) -> Result<TExpr, CompileError> {
        self.refuse_setup("'if' and 'match' with a value", span)?;
        let slot = self.alloc_anon_slot("__qed_value", Type::Void);
        self.targets.push(Target { slot, ty: None, expected: expected.cloned(), depth: self.scopes.len() });
        let checked = self.check_stmt(stmt);
        let target = self.targets.pop().expect("the target of this value");
        let mut setup = vec![declare(slot, span), checked?];
        let Some(ty) = target.ty.or(target.expected.filter(|ty| *ty != Type::Void)) else {
            return Err(self
                .err("E0301", span, "no branch tells the type of this value")
                .with_hint("add a type annotation like `let p: *Node = ...;`"));
        };
        // Branches before the first typed one may have given `null`.
        each_store(&mut setup, slot, &mut |store| {
            if let TStmt::StoreLocal { value: TExpr { ty: given @ Type::Null, .. }, .. } = store {
                *given = ty.clone();
            }
        });
        if !fills(&setup[1], slot) {
            return Err(self
                .err("E0231", span, "this 'match' gives no value when no arm fits")
                .with_hint("add a wildcard arm `_ => value`"));
        }
        Ok(self.waiting(slot, ty, setup, span))
    }

    /// The end of a branch: `slot = value`.
    pub(super) fn check_yield(&mut self, value: &Expr, span: Span) -> Result<TStmt, CompileError> {
        if let Some(stop) = self.check_panic(value)? {
            return Ok(stop);
        }
        let target = self.targets.last().expect("a value ends inside of its `if` or `match`");
        let (slot, depth) = (target.slot, target.depth);
        let known = target.ty.is_some();
        let want = target.ty.clone().or(target.expected.clone());
        let mut value = self.check_expr_expected(value, want.as_ref())?;
        if value.ty == Type::Void {
            return Err(self
                .err("E0301", span, "this branch ends with a call that returns nothing")
                .with_hint("end it with the value, or use a plain `if` or `match` without `let` or `=`"));
        }
        self.ensure_by_value(&value.ty, span)?;
        if let Some(want) = &want {
            if !self.types_compatible(want, &value.ty) {
                let text = if known { "the other branches give" } else { "the context needs" };
                let err = self.err("E0301", value.span, format!("this branch gives '{}', but {text} '{want}'", value.ty));
                let hint = self.mismatch_hint(want, &value.ty);
                return Err(err.with_hint(hint.unwrap_or("all branches must give the same type".into())));
            }
            if value.ty == Type::Null {
                value.ty = want.clone();
            }
        }
        if value.ty != Type::Null {
            let ty = want.unwrap_or_else(|| value.ty.clone());
            self.targets.last_mut().expect("still there").ty.get_or_insert(ty);
        }
        self.give_local(&mut value, depth);
        Ok(TStmt::StoreLocal { slot, value, span })
    }

    /// A local of the branch ends with it, so it gives its value away.
    fn give_local(&self, value: &mut TExpr, depth: usize) {
        if let TExprKind::LoadLocal(slot) = value.kind {
            if self.scopes[depth..].iter().any(|scope| scope.values().any(|(at, _)| *at == slot)) {
                value.kind = TExprKind::Move { slot };
            }
        }
    }

    /// `e?` for a `Result<T, E>` or an `Option<T>`.
    pub(super) fn check_try(&mut self, inner: &Expr, span: Span) -> Result<TExpr, CompileError> {
        self.refuse_setup("'?'", span)?;
        if self.defer_depth > 0 {
            return Err(self
                .err("E0324", span, "'?' cannot return from inside of 'defer'")
                .with_hint("handle the value with 'match' there"));
        }
        let mut outcome = self.check_expr(inner)?;
        let Some((source, bad)) = self.outcome_enum(&outcome.ty) else {
            return Err(self
                .err("E0324", span, format!("'?' needs a Result or an Option, found '{}'", outcome.ty))
                .with_hint("it gives the payload of Ok or Some, and returns Err or None from the function"));
        };
        let returned = self.return_type.clone();
        let fits = self.outcome_enum(&returned).is_some_and(|(target, at)| {
            target.display_name == source.display_name && target.payloads[at] == source.payloads[bad]
        });
        if !fits {
            let wants = match &source.payloads[bad] {
                Some(error) => format!("Result<..., {error}>"),
                None => "Option<...>".to_string(),
            };
            return Err(self
                .err("E0324", span, format!("'?' returns '{}' early, but this function returns '{returned}'", outcome.ty))
                .with_hint(format!("declare the return type as {wants}, or handle the value with 'match'")));
        }
        // `r?` takes the value out of the local.
        if let TExprKind::LoadLocal(slot) = outcome.kind {
            outcome.kind = TExprKind::Move { slot };
        }

        let ty = outcome.ty.clone();
        let matched = self.alloc_anon_slot("__qed_match", ty.clone());
        let load = |kind, ty: &Type| TExpr { kind, ty: ty.clone(), span };
        let field = |offset, field_ty: &Type| {
            let base = Box::new(load(TExprKind::LoadLocal(matched), &ty));
            load(TExprKind::FieldLoad { base, offset, field_ty: field_ty.clone() }, field_ty)
        };
        let int = |value| load(TExprKind::IntLit(value), &Type::Int);
        let tag = source.variants[bad].1;

        let mut leave = Vec::new();
        let result = if returned == ty {
            load(TExprKind::Move { slot: matched }, &ty)
        } else {
            let mut fields = vec![(0, Type::Int, int(tag))];
            if let Some(error) = &source.payloads[bad] {
                let slot = self.alloc_anon_slot("__qed_error", error.clone());
                leave.push(TStmt::StoreLocal { slot, value: field(8, error), span });
                fields.push((8, error.clone(), load(TExprKind::Move { slot }, error)));
            }
            let Type::Enum(key, _) = &returned else { unreachable!("checked above") };
            let kind = TExprKind::NewStruct {
                struct_key: key.clone(),
                size_bytes: self.struct_layouts.get(key).map_or(16, |l| l.size_bytes),
                field_inits: fields,
                arena_slot: None,
            };
            load(kind, &returned)
        };
        leave.push(TStmt::Return { value: Some(result), span, runtime_ensures: Vec::new() });
        let failed = TExprKind::Binary {
            op: BinOp::Eq,
            lhs: Box::new(field(0, &Type::Int)),
            rhs: Box::new(int(tag)),
            check_div_zero: false,
        };
        let mut setup = vec![
            TStmt::StoreLocal { slot: matched, value: outcome, span },
            TStmt::If { cond: load(failed, &Type::Bool), then_body: leave, else_body: None, span },
        ];
        let Some(payload) = source.payloads[1 - bad].clone() else {
            // `Result<void, E>`: nothing is left to use.
            let slot = self.alloc_anon_slot("__qed_value", Type::Int);
            setup.push(TStmt::StoreLocal { slot, value: int(0), span });
            return Ok(TExpr { ty: Type::Void, ..self.waiting(slot, Type::Int, setup, span) });
        };
        let slot = self.alloc_anon_slot("__qed_value", payload.clone());
        setup.push(TStmt::StoreLocal { slot, value: field(8, &payload), span });
        Ok(self.waiting(slot, payload, setup, span))
    }

    /// The enum behind a `Result` or `Option`, and the variant that `?` returns.
    /// `save();` would lose the error without a word.
    pub(super) fn reject_ignored_result(&self, value: &TExpr) -> Result<(), CompileError> {
        let is_result = matches!(&value.ty, Type::Enum(_, name) if name == "Result");
        if !is_result || self.outcome_enum(&value.ty).is_none() {
            return Ok(());
        }
        Err(self
            .err("E0325", value.span, format!("this '{}' may hold an error, and nothing looks at it", value.ty))
            .with_hint("pass it on with `?`, use `match`, or drop it on purpose with `let _ = ...;`"))
    }

    fn outcome_enum(&self, ty: &Type) -> Option<(EnumDef, usize)> {
        let Type::Enum(key, _) = ty else { return None };
        let def = self.find_enum_def_by_key(key).filter(|def| def.is_data && def.variants.len() == 2)?;
        let bad = match def.display_name.as_str() {
            "Result" => def.variants.iter().position(|(name, _)| name == "Err")?,
            "Option" => def.variants.iter().position(|(name, _)| name == "None")?,
            _ => return None,
        };
        Some((def.clone(), bad))
    }

    fn waiting(&mut self, slot: usize, ty: Type, setup: Vec<TStmt>, span: Span) -> TExpr {
        self.slot_types[slot] = ty.clone();
        self.setups.insert(slot, setup);
        TExpr { kind: TExprKind::Move { slot }, ty, span }
    }

    fn refuse_setup(&self, what: &str, span: Span) -> Result<(), CompileError> {
        if !self.in_contract {
            return Ok(());
        }
        Err(self
            .err("E0310", span, format!("{what} cannot be used in a contract"))
            .with_hint("call a function that computes the value"))
    }
}

/// `slot = move slot` tells the memory pass where the slot begins.
fn declare(slot: usize, span: Span) -> TStmt {
    TStmt::StoreLocal { slot, value: TExpr { kind: TExprKind::Move { slot }, ty: Type::Void, span }, span }
}

pub(super) fn is_declare(stmt: &TStmt) -> bool {
    matches!(stmt, TStmt::StoreLocal { slot, value, .. } if matches!(value.kind, TExprKind::Move { slot: from } if from == *slot))
}

/// Calls `f` for the stores into `slot` at the ends of the branches.
pub(super) fn each_store(stmts: &mut [TStmt], slot: usize, f: &mut dyn FnMut(&mut TStmt)) {
    for stmt in stmts {
        match stmt {
            TStmt::StoreLocal { slot: to, .. } if *to == slot => f(stmt),
            TStmt::Block(body) => each_store(body, slot, f),
            TStmt::If { then_body, else_body, .. } => {
                each_store(then_body, slot, f);
                each_store(else_body.as_deref_mut().unwrap_or_default(), slot, f);
            }
            _ => {}
        }
    }
}

/// True if the statement stores into the slot or never ends.
fn fills(stmt: &TStmt, slot: usize) -> bool {
    let body = |stmts: &[TStmt]| stmts.iter().any(|stmt| fills(stmt, slot));
    match stmt {
        TStmt::StoreLocal { slot: to, .. } => *to == slot,
        TStmt::Return { .. } | TStmt::Break | TStmt::Continue => true,
        TStmt::Block(stmts) | TStmt::Arena { body: stmts, .. } => body(stmts),
        TStmt::If { then_body, else_body, .. } => body(then_body) && else_body.as_deref().is_some_and(body),
        // The end of a `panic`.
        TStmt::While { cond, body, .. } => body.is_empty() && matches!(cond.kind, TExprKind::BoolLit(true)),
        _ => false,
    }
}
