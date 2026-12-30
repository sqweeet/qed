//! Walks over functions that make closures: what waits for the checker, and
//! how the bodies change once the captures are known.

use std::collections::{HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::scopes::{Origin, Visitor};

use super::super::mono::Monomorphizer;
use super::build::{block, define, field, new_struct, var};
use super::{owns, place_name, New};

/// See `Monomorphizer::settle_functions`.
pub(super) struct Settle<'a> {
    pub(super) mono: &'a mut Monomorphizer,
    pub(super) module: usize,
    pub(super) new: New<'a>,
    /// The number of functions around this place.
    pub(super) depth: usize,
    /// The outermost one uses something from around it, or itself.
    pub(super) has_captures: bool,
    /// The variable that will hold the function.
    pub(super) named: Option<String>,
    pub(super) waits: bool,
    pub(super) result: Result<(), CompileError>,
}

impl Visitor for Settle<'_> {
    fn enter_let(&mut self, name: &str, init: &Expr) {
        if self.depth == 0 && matches!(init.kind, ExprKind::Function { .. }) {
            self.named = Some(name.to_string());
        }
    }

    fn enter_function(&mut self, _: Span, _: bool) {
        self.depth += 1;
        if self.depth == 1 {
            self.has_captures = false;
        }
    }

    fn capture(&mut self, _: &str, _: usize, _: usize, depth: usize) {
        // Only a name from around the outermost function matters.
        self.has_captures |= depth == 0;
    }

    fn name(&mut self, id: Option<usize>, expr: &mut Expr) {
        let (ExprKind::Var(name) | ExprKind::Call { name, .. }) = &expr.kind else { return };
        self.has_captures |= id.is_none() && self.depth > 0 && self.named.as_ref() == Some(name);
    }

    fn leave_function(&mut self, expr: &mut Expr) {
        self.depth -= 1;
        if self.depth > 0 {
            return;
        }
        self.named = None;
        let span = expr.span;
        let ExprKind::Function { function, .. } = &mut expr.kind else { return };
        if !self.has_captures {
            // The name of the function around it tells the copies in the
            // instances of a generic function apart.
            function.name = format!("{FN_VALUE}{}", place_name(span, &self.mono.function));
            let name = var(&function.name, span);
            self.new.functions.push((self.module, (**function).clone()));
            *expr = name;
            return;
        }
        self.waits = true;
        if function.name.is_empty() {
            match self.mono.closure_of(self.module, function, span, &mut self.new) {
                Ok(symbol) => function.name = symbol,
                Err(error) => self.result = Err(error),
            }
        }
    }
}

/// Takes the function value at a place, or puts something else there.
pub(super) struct Take {
    pub(super) start: usize,
    pub(super) depth: usize,
    pub(super) taken: Option<Box<FunctionDecl>>,
    pub(super) new: Option<Expr>,
}

impl Visitor for Take {
    fn enter_function(&mut self, _: Span, _: bool) {
        self.depth += 1;
    }

    fn leave_function(&mut self, expr: &mut Expr) {
        self.depth -= 1;
        if self.depth > 0 || expr.span.start != self.start {
            return;
        }
        match self.new.take() {
            Some(new) => *expr = new,
            None => {
                let ExprKind::Function { function, .. } = &expr.kind else { return };
                self.taken = Some(function.clone());
            }
        }
    }
}

/// Finds the variable that holds the closure of a place, and which variables
/// get a new value.
pub(super) struct Fixed {
    pub(super) start: usize,
    pub(super) depth: usize,
    pub(super) id: Option<usize>,
    pub(super) written: HashSet<usize>,
}

impl Visitor for Fixed {
    fn enter_function(&mut self, _: Span, _: bool) {
        self.depth += 1;
    }

    fn leave_function(&mut self, _: &mut Expr) {
        self.depth -= 1;
    }

    fn leave_let(&mut self, id: usize, stmt: &mut Stmt) {
        let Stmt::Let { init, .. } = stmt else { return };
        if self.depth == 0 && init.span.start == self.start && matches!(init.kind, ExprKind::MethodCall { .. }) {
            self.id = Some(id);
        }
    }

    fn write(&mut self, id: Option<usize>, _: &mut AssignTarget) {
        self.written.extend(id);
    }
}

/// Rewrites the body of a closure: a captured variable that it changes stays
/// in the struct, and its own name is a call with the same struct.
pub(super) struct Inside {
    pub(super) in_place: HashSet<String>,
    pub(super) own_name: Option<String>,
    pub(super) function: String,
    pub(super) env: Option<String>,
    pub(super) whole: Expr,
    /// The functions around this place: a `move` function with the variables
    /// in the struct that it copies.
    pub(super) open: Vec<Option<Vec<String>>>,
}

impl Inside {
    /// The variable stays in the struct, except for the copy that a `move`
    /// function around this place makes. Its name stands for the copy then.
    fn is_in_place(&mut self, name: &str) -> bool {
        if self.env.is_none() || !self.in_place.contains(name) {
            return false;
        }
        let Some(copied) = self.open.iter_mut().find_map(Option::as_mut) else { return true };
        if !copied.iter().any(|known| known == name) {
            copied.push(name.to_string());
        }
        false
    }
}

impl Visitor for Inside {
    fn enter_function(&mut self, _: Span, is_move: bool) {
        self.open.push(is_move.then(Vec::new));
    }

    fn leave_function(&mut self, expr: &mut Expr) {
        let copied = self.open.pop().expect("the function that ends").unwrap_or_default();
        let env = var(self.env.as_deref().unwrap_or_default(), expr.span);
        copy_first(expr, &copied, &|name| field(env.clone(), name));
    }

    fn name(&mut self, id: Option<usize>, target: &mut Expr) {
        let span = target.span;
        let (ExprKind::Var(name) | ExprKind::Call { name, .. }) = &target.kind else { return };
        if id.is_some() {
            return;
        }
        let name = &name.clone();
        if self.is_in_place(name) {
            let env = self.env.as_deref().unwrap_or_default();
            replace_name(target, field(var(env, span), name));
        } else if self.own_name.as_ref() == Some(name) {
            match &mut target.kind {
                ExprKind::Call { name, args, .. } => {
                    name.clone_from(&self.function);
                    args.splice(0..0, self.env.iter().map(|env| var(env, span)));
                }
                _ if self.env.is_none() => *target = var(&self.function, span),
                _ => *target = self.whole.clone(),
            }
        }
    }

    fn write(&mut self, id: Option<usize>, target: &mut AssignTarget) {
        let AssignTarget::Var(name) = target else { return };
        if id.is_none() && self.is_in_place(name) {
            let env = self.env.as_deref().unwrap_or_default();
            *target = AssignTarget::Field { base: var(env, self.whole.span), field: name.clone() };
        }
    }
}

/// A variable is read, or the function in it is called.
fn replace_name(target: &mut Expr, place: Expr) {
    match &mut target.kind {
        ExprKind::Call { args, .. } => {
            let args = std::mem::take(args);
            target.kind = ExprKind::CallValue { callee: Box::new(place), args };
        }
        _ => *target = place,
    }
}

/// Moves variables to the heap, so that closures can share them: `let x = 1;`
/// becomes `let x = new Cell { v: 1 };`, and `x` is `x.v` from then on.
pub(super) struct Boxer {
    pub(super) cells: HashMap<(String, usize), (String, Type)>,
    pub(super) known: HashMap<usize, (String, String, Type)>,
    /// The `move` functions around this place, with the variables they copy.
    pub(super) open: Vec<Vec<String>>,
}

impl Boxer {
    fn new_cell(&self, id: usize, init: Expr) -> Option<Expr> {
        let (_, cell, _) = self.known.get(&id)?;
        let span = init.span;
        Some(new_struct(0, cell, vec![("v".to_string(), init)], span))
    }
}

impl Visitor for Boxer {
    fn declare(&mut self, id: usize, name: &str, span: Span, _: Origin) {
        if let Some((cell, ty)) = self.cells.get(&(name.to_string(), span.start)) {
            self.known.insert(id, (name.to_string(), cell.clone(), ty.clone()));
        }
    }

    fn name(&mut self, id: Option<usize>, target: &mut Expr) {
        if let Some((name, ..)) = id.and_then(|id| self.known.get(&id)) {
            let place = field(var(name, target.span), "v");
            replace_name(target, place);
        }
    }

    fn write(&mut self, id: Option<usize>, target: &mut AssignTarget) {
        if let Some((name, ..)) = id.and_then(|id| self.known.get(&id)) {
            *target = AssignTarget::Field { base: var(name, Span::dummy()), field: "v".to_string() };
        }
    }

    fn leave_return(&mut self, id: usize, value: &mut Expr) {
        if self.known.get(&id).is_some_and(|(_, _, ty)| owns(ty)) {
            let span = value.span;
            let place = std::mem::replace(value, var("", span));
            value.kind = ExprKind::Move(Box::new(place));
        }
    }

    fn leave_let(&mut self, id: usize, stmt: &mut Stmt) {
        let Stmt::Let { ty, init, .. } = stmt else { return };
        if let Some(new) = self.new_cell(id, init.clone()) {
            (*ty, *init) = (None, new);
        }
    }

    fn leave_body(&mut self, ids: &[usize], body: &mut Block) {
        let span = body.span;
        let cells = ids.iter().filter_map(|id| {
            let name = &self.known.get(id)?.0;
            Some(define(name, self.new_cell(*id, var(name, span))?))
        });
        let mut stmts: Vec<Stmt> = cells.collect();
        if !stmts.is_empty() {
            let inner = std::mem::replace(body, block(Vec::new(), span));
            stmts.push(Stmt::Block(inner));
            body.stmts.push(Stmt::Block(block(stmts, span)));
        }
    }

    fn enter_function(&mut self, _: Span, _: bool) {
        self.open.push(Vec::new());
    }

    fn capture(&mut self, name: &str, outer: usize, inner: usize, depth: usize) {
        if outer != inner && self.known.contains_key(&outer) {
            self.open[depth].push(name.to_string());
        }
    }

    /// `move fn() { x }` copies the value and not the cell.
    fn leave_function(&mut self, expr: &mut Expr) {
        let copied = self.open.pop().expect("the function that ends");
        copy_first(expr, &copied, &|name| field(var(name, Span::dummy()), "v"));
    }
}

/// `move fn() { x }` becomes `{ let x = <place of x>; move fn() { x } }`.
fn copy_first(expr: &mut Expr, copied: &[String], place: &dyn Fn(&str) -> Expr) {
    if copied.is_empty() {
        return;
    }
    let span = expr.span;
    let mut stmts: Vec<Stmt> = copied
        .iter()
        .map(|name| {
            let mut value = place(name);
            value.span = span;
            define(name, value)
        })
        .collect();
    stmts.push(Stmt::Yield { value: std::mem::replace(expr, var("", span)), span });
    expr.kind = ExprKind::Value(Box::new(Stmt::Block(block(stmts, span))));
}
