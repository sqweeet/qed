//! Walks a function and tells which declaration every name belongs to.
//!
//! Closures need this before types are known: which variables of the function
//! around it a function value uses, and who writes them. See
//! `syntax/captures.rs` and `sema/closures.rs`.
use crate::diagnostics::Span;

use super::ast::*;

/// How a variable came to be.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Origin {
    Let,
    /// `for let i = 0; ...`: a new variable for every round.
    Loop,
    /// The counter of `for i in 0..n`: a new value would change the loop.
    Counter,
    /// A parameter, a loop variable or a name in a pattern: the body that
    /// follows it can hold a declaration of its own.
    Header,
}

/// What a walk does with the names it finds. `id` counts the declarations in
/// the order of the text and is `None` for a name from outside.
pub(crate) trait Visitor {
    fn declare(&mut self, _id: usize, _name: &str, _span: Span, _origin: Origin) {}
    /// A variable that is read or called: `ExprKind::Var` or `ExprKind::Call`.
    fn name(&mut self, _id: Option<usize>, _expr: &mut Expr) {}
    /// `x = value`: the target is `AssignTarget::Var`.
    fn write(&mut self, _id: Option<usize>, _target: &mut AssignTarget) {}
    /// `x.a = value` or `x.method()`, which may change `x` in place.
    fn touch(&mut self, _id: Option<usize>, _name: &str) {}
    /// `x.a[i] = value`, `x.a[i].method()` or `x.a.ptr`: this changes `x` only
    /// if `a` is an inline array. With `any_time` it happens through an
    /// address, so it may also happen later.
    fn touch_element(&mut self, _id: Option<usize>, _any_time: bool) {}
    /// A function value uses a variable from around it. In a `move` function
    /// the name stands for the copy `inner` from now on. `depth` counts the
    /// functions around this one.
    fn capture(&mut self, _name: &str, _outer: usize, _inner: usize, _depth: usize) {}
    fn enter_let(&mut self, _name: &str, _init: &Expr) {}
    /// `return x;`
    fn leave_return(&mut self, _id: usize, _value: &mut Expr) {}
    fn enter_function(&mut self, _span: Span, _is_move: bool) {}
    fn leave_function(&mut self, _expr: &mut Expr) {}
    fn enter_loop(&mut self) {}
    /// The step of a `for` loop, which declared these variables.
    fn enter_step(&mut self) {}
    fn leave_step(&mut self) {}
    fn leave_loop(&mut self) {}
    fn enter_defer(&mut self) {}
    fn leave_defer(&mut self) {}
    /// The end of `let`, with what it declared.
    fn leave_let(&mut self, _id: usize, _stmt: &mut Stmt) {}
    /// The body of a function, loop or arm that declared these names.
    fn leave_body(&mut self, _ids: &[usize], _body: &mut Block) {}
}

#[derive(Clone, Copy, PartialEq)]
enum Frame {
    Block,
    Function,
    Move,
}

struct Scope {
    names: Vec<(String, usize)>,
    frame: Frame,
}

pub(crate) struct Walker<'v, V> {
    scopes: Vec<Scope>,
    next: usize,
    pub visitor: &'v mut V,
}

impl<'v, V: Visitor> Walker<'v, V> {
    pub fn new(visitor: &'v mut V) -> Self {
        Self { scopes: Vec::new(), next: 0, visitor }
    }

    /// The contracts are left out: they are not allowed to hold closures, and
    /// they see the parameters as the caller gave them.
    pub fn function(&mut self, function: &mut FunctionDecl) {
        self.scope(Frame::Block, |w| w.signature_and_body(function));
    }

    pub fn body(&mut self, body: &mut Block) {
        self.block(body);
    }

    fn signature_and_body(&mut self, function: &mut FunctionDecl) {
        function.params.iter_mut().filter_map(|p| p.default.as_mut()).for_each(|value| self.expr(value));
        let ids: Vec<usize> = function.params.iter().map(|p| self.declare(&p.name, p.span, Origin::Header)).collect();
        self.block(&mut function.body);
        self.visitor.leave_body(&ids, &mut function.body);
    }

    fn scope(&mut self, frame: Frame, inside: impl FnOnce(&mut Self)) {
        self.scopes.push(Scope { names: Vec::new(), frame });
        inside(self);
        self.scopes.pop();
    }

    fn declare(&mut self, name: &str, span: Span, origin: Origin) -> usize {
        let id = self.next;
        self.next += 1;
        self.scopes.last_mut().expect("a scope").names.push((name.to_string(), id));
        self.visitor.declare(id, name, span, origin);
        id
    }

    fn find(&mut self, name: &str) -> Option<usize> {
        let of = |scope: &Scope| scope.names.iter().rev().find(|(known, _)| known == name).map(|(_, id)| *id);
        let (at, mut id) = self.scopes.iter().enumerate().rev().find_map(|(at, scope)| Some((at, of(scope)?)))?;
        for inner in at + 1..self.scopes.len() {
            let outer = id;
            match self.scopes[inner].frame {
                Frame::Block => continue,
                Frame::Function => {}
                Frame::Move => {
                    id = self.next;
                    self.next += 1;
                    self.scopes[inner].names.push((name.to_string(), id));
                }
            }
            let depth = self.scopes[..inner].iter().filter(|s| s.frame != Frame::Block).count();
            self.visitor.capture(name, outer, id, depth);
        }
        Some(id)
    }

    fn touch(&mut self, mut place: &Expr) {
        while let ExprKind::FieldAccess { base, .. } = &place.kind {
            place = base;
        }
        if let ExprKind::Var(name) = &place.kind {
            let id = self.find(name);
            self.visitor.touch(id, name);
        } else {
            self.touch_element(place, false);
        }
    }

    fn touch_element(&mut self, mut place: &Expr, any_time: bool) {
        while let ExprKind::FieldAccess { base, .. } | ExprKind::Index { base, .. } = &place.kind {
            place = base;
        }
        if let ExprKind::Var(name) = &place.kind {
            let id = self.find(name);
            self.visitor.touch_element(id, any_time);
        }
    }

    pub fn block(&mut self, block: &mut Block) {
        self.scope(Frame::Block, |w| block.stmts.iter_mut().for_each(|s| w.stmt(s)));
    }

    /// A body whose header declares names: a loop or the arm of a `match`.
    fn headed(&mut self, names: &[(String, Span, Origin)], body: &mut Block) {
        self.scope(Frame::Block, |w| {
            let ids: Vec<usize> = names.iter().map(|(name, span, origin)| w.declare(name, *span, *origin)).collect();
            w.block(body);
            w.visitor.leave_body(&ids, body);
        });
    }

    fn clauses(&mut self, clauses: &mut [ContractClause]) {
        clauses.iter_mut().for_each(|c| self.expr(&mut c.expr));
    }

    fn stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Let { name, init, span, .. } => {
                self.visitor.enter_let(name, init);
                self.expr(init);
                let id = self.declare(name, *span, Origin::Let);
                self.visitor.leave_let(id, stmt);
            }
            Stmt::Assign { target, value, .. } => {
                self.expr(value);
                match target {
                    AssignTarget::Var(name) => {
                        let id = self.find(name);
                        self.visitor.write(id, target);
                    }
                    AssignTarget::Index { base, index } => {
                        self.touch_element(base, false);
                        self.expr(base);
                        self.expr(index);
                    }
                    AssignTarget::Field { base, .. } => {
                        self.touch(base);
                        self.expr(base);
                    }
                }
            }
            Stmt::Expr { expr, .. } | Stmt::Prove { cond: expr, .. } | Stmt::Yield { value: expr, .. } => self.expr(expr),
            Stmt::If { cond, then_block, else_branch, .. } => {
                self.expr(cond);
                self.block(then_block);
                match else_branch {
                    Some(ElseBranch::Else(block)) => self.block(block),
                    Some(ElseBranch::ElseIf(stmt)) => self.stmt(stmt),
                    None => {}
                }
            }
            Stmt::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                // A name compares with a number, but it names a tuple or the value next to `Some(_)`.
                let names_whole = scrutinee.is_tuple_literal() || arms.iter().any(|arm| arm.pattern.takes_apart());
                arms.iter_mut().for_each(|arm| self.arm(arm, names_whole));
            }
            Stmt::While { cond, invariants, body, .. } => {
                self.visitor.enter_loop();
                self.expr(cond);
                self.clauses(invariants);
                self.block(body);
                self.visitor.leave_loop();
            }
            Stmt::For { init, cond, step, invariants, body, .. } => self.scope(Frame::Block, |w| {
                if let Some(init) = init {
                    match &mut **init {
                        Stmt::Let { name, init: value, span, .. } => {
                            w.expr(value);
                            let id = w.declare(name, *span, Origin::Loop);
                            w.visitor.leave_let(id, init);
                        }
                        init => w.stmt(init),
                    }
                }
                w.visitor.enter_loop();
                cond.iter_mut().for_each(|c| w.expr(c));
                w.clauses(invariants);
                w.block(body);
                w.visitor.enter_step();
                step.iter_mut().for_each(|s| w.stmt(s));
                w.visitor.leave_step();
                w.visitor.leave_loop();
            }),
            Stmt::ForRange { var, start, end, invariants, body, span } => {
                self.expr(start);
                self.expr(end);
                self.looped(&[(var.clone(), *span, Origin::Counter)], invariants, body);
            }
            Stmt::ForIn { index, var, iter, invariants, body, span } => {
                self.expr(iter);
                let names: Vec<_> = index.iter().map(|name| (name.clone(), *span, Origin::Counter)).chain([(var.clone(), *span, Origin::Header)]).collect();
                self.looped(&names, invariants, body);
            }
            Stmt::Return { value: Some(value), .. } => {
                let id = if let ExprKind::Var(name) = &value.kind { self.find(&name.clone()) } else { None };
                self.expr(value);
                if let Some(id) = id {
                    self.visitor.leave_return(id, value);
                }
            }
            Stmt::Return { value: None, .. } => {}
            Stmt::Defer { stmt, .. } => {
                self.visitor.enter_defer();
                self.stmt(stmt);
                self.visitor.leave_defer();
            }
            Stmt::Arena { name, body, span } => {
                let names: Vec<_> = name.iter().map(|name| (name.clone(), *span, Origin::Header)).collect();
                self.headed(&names, body);
            }
            Stmt::Block(body) => self.block(body),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }

    fn looped(&mut self, names: &[(String, Span, Origin)], invariants: &mut [ContractClause], body: &mut Block) {
        self.visitor.enter_loop();
        self.scope(Frame::Block, |w| {
            // The visitor does not know these: only the body has a header.
            for (name, ..) in names {
                w.scopes.last_mut().expect("the scope above").names.push((name.clone(), w.next));
                w.next += 1;
            }
            w.clauses(invariants);
        });
        self.headed(names, body);
        self.visitor.leave_loop();
    }

    fn arm(&mut self, arm: &mut MatchArm, names_whole: bool) {
        let mut names = Vec::new();
        self.pattern(&mut arm.pattern, names_whole, &mut names);
        self.headed(&names, &mut arm.body);
    }

    /// Collects the names that a pattern gives. A constant looks the same: the
    /// types tell them apart later, and refuse a constant that a variable hides.
    fn pattern(&mut self, pattern: &mut MatchPattern, is_name: bool, names: &mut Vec<(String, Span, Origin)>) {
        let MatchPattern::Any(parts) = pattern else { return };
        for PatternPart { value, end, inner, .. } in parts {
            match inner {
                Some(Inner::Tuple(inner)) => inner.iter_mut().for_each(|p| self.pattern(p, true, names)),
                Some(Inner::Payload(inner)) => self.pattern(inner, true, names),
                None => match &mut value.kind {
                    ExprKind::Var(name) if is_name && end.is_none() => names.push((name.clone(), value.span, Origin::Header)),
                    ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => {
                        names.extend(args.iter().filter_map(|arg| match &arg.kind {
                            ExprKind::Var(name) => Some((name.clone(), arg.span, Origin::Header)),
                            _ => None,
                        }));
                    }
                    _ => self.expr(value),
                },
            }
            end.iter_mut().for_each(|end| self.expr(end));
        }
    }

    fn name(&mut self, expr: &mut Expr) {
        let (ExprKind::Var(name) | ExprKind::Call { name, .. }) = &expr.kind else { unreachable!("a name") };
        let id = self.find(&name.clone());
        self.visitor.name(id, expr);
    }

    pub fn expr(&mut self, expr: &mut Expr) {
        let span = expr.span;
        match &mut expr.kind {
            ExprKind::Var(_) => self.name(expr),
            ExprKind::Call { module, args, .. } => {
                args.iter_mut().for_each(|a| self.expr(a));
                if module.is_none() {
                    self.name(expr);
                }
            }
            ExprKind::Function { function, is_move } => {
                self.visitor.enter_function(span, *is_move);
                let frame = if *is_move { Frame::Move } else { Frame::Function };
                self.scope(frame, |w| w.scope(Frame::Block, |w| w.signature_and_body(function)));
                self.visitor.leave_function(expr);
            }
            ExprKind::Unary { expr, .. } | ExprKind::Move(expr) | ExprKind::Try(expr) | ExprKind::Cast { expr, .. } => {
                self.expr(expr);
            }
            ExprKind::Value(stmt) => self.stmt(stmt),
            ExprKind::CallValue { callee, args } => {
                self.expr(callee);
                args.iter_mut().for_each(|a| self.expr(a));
            }
            ExprKind::Range { base, start, end } => {
                self.expr(base);
                start.iter_mut().chain(end).for_each(|bound| self.expr(bound));
            }
            ExprKind::Binary { lhs, rhs, .. } | ExprKind::Index { base: lhs, index: rhs } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            ExprKind::FieldAccess { base, field } => {
                if field == "ptr" {
                    self.touch_element(base, true);
                }
                self.expr(base);
            }
            ExprKind::NewArray { len, .. } => self.expr(len),
            ExprKind::MakeSlice { lens: exprs, .. } | ExprKind::ArrayLit { elems: exprs } => {
                exprs.iter_mut().for_each(|e| self.expr(e));
            }
            ExprKind::FormatStr { parts } => parts.iter_mut().for_each(|part| {
                if let FmtPart::Expr(expr, _) = part {
                    self.expr(expr);
                }
            }),
            ExprKind::NewStruct { fields, .. } => fields.iter_mut().for_each(|(_, value, _)| self.expr(value)),
            ExprKind::MethodCall { base, args, .. } => {
                self.touch(base);
                self.expr(base);
                args.iter_mut().for_each(|a| self.expr(a));
            }
            ExprKind::IntLit(_) | ExprKind::FloatLit(_) | ExprKind::BoolLit(_) | ExprKind::StrLit(_) | ExprKind::NullLit => {}
        }
    }
}
