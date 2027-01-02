//! Function values that use variables from around them: what they take, and
//! what it means for these variables. The rest is in `sema/closures.rs`.
use crate::diagnostics::{CompileError, Span};
use crate::sema::closures::{self, call_name, closure_name, closure_type, Closure, Field, Source, Variable, ENV};
use crate::sema::infer::Place;
use crate::sema::ir::*;
use crate::syntax::ast::*;
use crate::syntax::captures::Capture;

use super::typecall::call;
use super::FnChecker;

impl FnChecker<'_> {
    /// `fn(x: int) -> int { return x + a; }`. The value only stands for the
    /// closure in this round, the next one finds it in its place.
    pub(super) fn check_function_value(
        &mut self,
        function: &FunctionDecl,
        is_move: bool,
        own_name: Option<&str>,
        span: Span,
    ) -> Result<TExpr, CompileError> {
        if function.name.is_empty() {
            return Err(self.err("E0301", span, "a function cannot be written here"));
        }
        if let Some(param) = function.params.iter().find(|p| p.is_owned) {
            let message = format!("a closure cannot take over its parameter '{}'", param.name);
            return Err(self.err("E0301", param.span, message).with_hint("remove `own`, or use a function with a name"));
        }
        if !function.requires.is_empty() || !function.ensures.is_empty() {
            return Err(self
                .err("E0402", span, "a closure cannot have contracts, because its type does not show them")
                .with_hint("use a function with a name, or `assert` inside of the closure"));
        }
        let mut fields = Vec::new();
        let mut shares = false;
        for capture in self.captures.get(&span.start).cloned().unwrap_or_default() {
            let Some((_, ty)) = self.lookup_var(&capture.name) else { continue };
            if is_move {
                fields.push(self.moved(&capture, ty));
            } else if capture.shared || self.changes_value(&ty, capture.touched, capture.element_touched) {
                self.share(&capture, ty, span)?;
                shares = true;
            } else {
                fields.push(Field { name: capture.name, ty, is_owned: false, in_place: false });
            }
        }
        if !shares {
            let own_name = own_name.filter(|name| self.is_unknown(name)).map(str::to_string);
            let place = Place { module: self.module.id, function: self.function.clone(), start: span.start };
            self.generics.closures.made.borrow_mut().push(Closure { place, span, captures: fields, own_name });
        }
        Ok(self.later(&function.name, span))
    }

    fn later(&mut self, symbol: &str, span: Span) -> TExpr {
        let ty = closure_type(symbol);
        let slot = self.alloc_anon_slot("__qed_closure", ty.clone());
        TExpr { kind: TExprKind::LoadLocal(slot), ty, span }
    }

    /// A write to a part or an element changes the variable itself if that lies
    /// inside of it.
    fn changes_value(&self, ty: &Type, part: bool, element: bool) -> bool {
        part && self.is_struct_value(ty) || element && self.holds_array(ty)
    }

    fn moved(&self, capture: &Capture, ty: Type) -> Field {
        let layout = self.value_layout(&ty);
        let is_owned = match &ty {
            Type::Str | Type::Slice(_) | Type::Pointer(_) => true,
            _ => layout.is_some_and(|l| !l.is_copyable),
        };
        let in_place = capture.own_written || self.changes_value(&ty, capture.own_touched, capture.own_element_touched);
        Field { name: capture.name.clone(), ty, is_owned, in_place }
    }

    /// The variable has to live where both sides can change it.
    fn share(&self, capture: &Capture, ty: Type, span: Span) -> Result<(), CompileError> {
        if capture.in_loop {
            let message = format!("this closure uses the loop variable '{}', which changes inside of the loop", capture.name);
            return Err(self
                .err("E0309", span, message)
                .with_hint("a closure sees the value of one round: copy it to a variable of the body first, or change it in the loop header only"));
        }
        let variable = Variable {
            module: self.module.id,
            function: self.function.clone(),
            name: capture.name.clone(),
            start: capture.declared,
        };
        self.generics.closures.cells.borrow_mut().insert(variable, ty);
        Ok(())
    }

    /// `let f = <the closure written at this place>;`, or the copy of such an
    /// `f` that a closure around this place took.
    pub(super) fn note_closure(&mut self, slot: usize, init: &Expr) {
        if closure_name(&self.slot_types[slot]).is_none() {
            return;
        }
        let known = &self.generics.closures;
        let name = match self.capture_of(init) {
            Some(capture) => known.captured.get(&capture),
            None => {
                let place = Place { module: self.module.id, function: self.function.clone(), start: init.span.start };
                known.fixed.get(&place)
            }
        };
        self.fixed.extend(name.map(|name| (slot, name.clone())));
    }

    /// `env.f` for the struct with the captures of this function.
    fn capture_of(&self, value: &Expr) -> Option<closures::Capture> {
        let ExprKind::FieldAccess { base, field } = &value.kind else { return None };
        let ExprKind::Var(name) = &base.kind else { return None };
        let (_, Type::Pointer(env)) = self.lookup_var(name)? else { return None };
        match *env {
            Type::Struct(_, env) if env.starts_with(ENV) => {
                Some(closures::Capture { module: self.module.id, env, field: field.clone() })
            }
            _ => None,
        }
    }

    /// The struct with the captures of a closure is made here: which of them
    /// are closures that never change?
    pub(super) fn note_captures(&self, env: &str, fields: &[(String, Expr, Span)]) {
        if !env.starts_with(ENV) {
            return;
        }
        let known = &self.generics.closures;
        for (field, value, _) in fields {
            let ExprKind::Var(name) = &value.kind else { continue };
            let Some(function) = self.lookup_var(name).and_then(|(slot, _)| self.fixed.get(&slot)) else { continue };
            let capture = closures::Capture { module: self.module.id, env: env.to_string(), field: field.clone() };
            if !known.captured.contains_key(&capture) {
                known.found.borrow_mut().insert(capture, function.clone());
            }
        }
    }

    fn value_layout(&self, ty: &Type) -> Option<&StructLayout> {
        match ty {
            Type::Struct(Some(module), name) => self.struct_layouts.get(&format!("{module}::{name}")),
            Type::Enum(key, _) => self.struct_layouts.get(key),
            _ => None,
        }
    }

    fn is_struct_value(&self, ty: &Type) -> bool {
        matches!(ty, Type::Struct(..))
    }

    /// Does the name mean nothing here yet?
    fn is_unknown(&self, name: &str) -> bool {
        self.lookup_var(name).is_none()
            && !self.sigs[self.module.id].contains_key(name)
            && !self.module.imported_symbols.contains_key(name)
            && !self.generics.functions.contains_key(&(self.module.id, name.to_string()))
            && !self.consts.contains_key(&(self.module.id, name.to_string()))
    }

    /// `f(1)` for a closure `f`.
    pub(super) fn call_closure(&mut self, callee: TExpr, args: &[Expr], span: Span) -> Result<TExpr, CompileError> {
        let symbol = closure_name(&callee.ty).expect("a closure");
        let sigs = self.sigs;
        let sig = &sigs[0][&call_name(symbol)];
        let expected = sig.params.len() - 1;
        if args.len() != expected {
            return Err(self.err("E0318", span, format!("the closure expects {expected} argument(s), got {}", args.len())));
        }
        if let Some(name) = direct_local(&callee).and_then(|slot| self.fixed.get(&slot)) {
            let sig = &sigs[self.module.id][name];
            let kind = TExprKind::FieldLoad { base: Box::new(callee), offset: 8, field_ty: sig.params[0].1.clone() };
            let env = TExpr { kind, ty: sig.params[0].1.clone(), span };
            let args = self.check_args("the closure", sig, Some(env), args, span)?;
            return Ok(call(sig, args, span));
        }
        let args = self.check_args("the closure", sig, Some(callee), args, span)?;
        Ok(call(sig, args, span))
    }

    /// A plain function where a closure of the same signature is expected.
    pub(super) fn fit_closure(&mut self, value: TExpr, want: &Type) -> TExpr {
        let (Some(symbol), Type::Fn { params, ret }) = (closure_name(want), &value.ty) else { return value };
        if crate::sema::closures::closure_symbol(params, ret) != symbol {
            return value;
        }
        let source = match &value.kind {
            TExprKind::FuncRef { target_sym } => self.function_named(target_sym),
            _ => Source::Pointer,
        };
        let def = &self.enums[&(0, symbol.to_string())];
        let name = source.variant();
        let Some(tag) = def.variants.iter().find(|(known, _)| *known == name).map(|(_, tag)| *tag) else {
            self.generics.closures.sources.borrow_mut().push((symbol.to_string(), source));
            return self.later(symbol, value.span);
        };
        let span = value.span;
        let mut field_inits = vec![(0, Type::Int, TExpr { kind: TExprKind::IntLit(tag), ty: Type::Int, span })];
        if source == Source::Pointer {
            field_inits.push((8, value.ty.clone(), value));
        }
        let key = def.canonical_key.clone();
        let size_bytes = self.struct_layouts[&key].size_bytes;
        let kind = TExprKind::NewStruct { struct_key: key, size_bytes, field_inits, arena_slot: None };
        TExpr { kind, ty: want.clone(), span }
    }

    fn function_named(&self, symbol: &str) -> Source {
        let found = self.sigs.iter().enumerate().find_map(|(module, sigs)| {
            let (name, _) = sigs.iter().find(|(_, sig)| sig.sym_name == symbol)?;
            Some(Source::Function { module, name: name.clone() })
        });
        found.unwrap_or(Source::Pointer)
    }
}

/// Why a closure does not fit where a plain function is expected.
pub(super) fn closure_hint(expected: &Type, actual: &Type) -> Option<String> {
    let (Type::Fn { params, ret }, Some(_)) = (expected, closure_name(actual)) else { return None };
    let wanted = Type::Closure { params: params.clone(), ret: ret.clone() };
    Some(format!(
        "a closure carries the variables it uses, and '{expected}' has no place for them: use only its parameters, or take a '{wanted}'"
    ))
}

/// `let f = fn() -> int => 1;` makes a plain function pointer, which cannot take
/// a closure later.
pub(super) fn variable_hint(expected: &Type, actual: &Type) -> Option<String> {
    closure_hint(expected, actual)?;
    Some(format!("the variable is a plain '{expected}', which has no place for what a closure carries: declare it as `let name: {actual} = ...`"))
}

fn direct_local(value: &TExpr) -> Option<usize> {
    match value.kind {
        TExprKind::LoadLocal(slot) => Some(slot),
        _ => None,
    }
}
