//! Loops, their labels and the steps of ranges.
//!
//! A `break outer` sets a variable and leaves the loops in between one by one,
//! `for i in a..b step k` becomes a C-style `for`. Nothing after the parser
//! knows about either.
use std::collections::BTreeSet;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::token::TokenKind;

use super::stmt::either;
use super::Parser;

pub(super) struct Loop {
    label: Option<String>,
    /// Places in `Parser::loops` of outer loops that a jump in here leads to.
    jumps: BTreeSet<usize>,
}

/// What the variable of a jump tells the loops in between.
const BREAK: i64 = 1;
const CONTINUE: i64 = 2;

const START: &str = "start of the range";
const STOP: &str = "end of the range";
const STEP: &str = "step of the range";

/// A name that no program can write.
fn jump_to(target: usize) -> String {
    format!("jump to loop {target}")
}

fn int(value: i64, span: Span) -> Expr {
    Expr { kind: ExprKind::IntLit(value), span }
}

fn var(name: &str, span: Span) -> Expr {
    Expr { kind: ExprKind::Var(name.to_string()), span }
}

fn binary(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    let span = lhs.span;
    Expr { kind: ExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) }, span }
}

fn define(name: &str, init: Expr) -> Stmt {
    let span = init.span;
    Stmt::Let { name: name.to_string(), ty: Some(Type::Int), init, span }
}

fn set(name: &str, op: AssignOp, value: Expr) -> Stmt {
    let span = value.span;
    Stmt::Assign { target: AssignTarget::Var(name.to_string()), op, value, span }
}

fn when(cond: Expr, stmt: Stmt) -> Stmt {
    let span = cond.span;
    Stmt::If { cond, then_block: Block { stmts: vec![stmt], span }, else_branch: None, span }
}

impl Parser<'_> {
    /// `outer: for ...`, `outer: while ...` or `outer: loop ...`.
    pub(super) fn parse_labelled_loop(&mut self) -> Result<Stmt, CompileError> {
        let label = self.expect_ident("E0214", "expected a label")?;
        self.expect_kind(&TokenKind::Colon, "E0214", "expected ':' after the label")?;
        match self.peek_kind() {
            TokenKind::While => self.parse_while_stmt(Some(label)),
            TokenKind::For => self.parse_for_stmt(Some(label)),
            TokenKind::Ident(word) if word == "loop" => self.parse_endless_loop(Some(label)),
            _ => Err(self
                .error_here("E0214", "only a loop can have a label")
                .with_hint("write `outer: for ...`, `outer: while ...` or `outer: loop { ... }`")),
        }
    }

    /// `break`, `continue`, `break outer` or `continue outer`.
    pub(super) fn parse_jump(&mut self) -> Result<Stmt, CompileError> {
        let is_break = self.check(&TokenKind::Break);
        let span = self.advance().span;
        let plain = |is_break| if is_break { Stmt::Break { span } } else { Stmt::Continue { span } };
        let TokenKind::Ident(label) = self.peek_kind().clone() else { return Ok(plain(is_break)) };
        let Some(target) = self.loops.iter().rposition(|l| l.label.as_ref() == Some(&label)) else {
            return Err(self
                .error_here("E0214", &format!("no loop around this place has the label '{label}'"))
                .with_hint(format!("write the label before the loop: `{label}: for ...`")));
        };
        self.advance();
        if target + 1 == self.loops.len() {
            return Ok(plain(is_break));
        }
        for inner in &mut self.loops[target + 1..] {
            inner.jumps.insert(target);
        }
        let kind = int(if is_break { BREAK } else { CONTINUE }, span);
        Ok(Stmt::Block(Block { stmts: vec![set(&jump_to(target), AssignOp::Assign, kind), plain(true)], span }))
    }

    /// Parses the block of a loop. `build` makes the loop around it.
    fn loop_with_body(
        &mut self,
        label: Option<String>,
        span: Span,
        build: impl FnOnce(Block) -> Stmt,
    ) -> Result<Stmt, CompileError> {
        self.loops.push(Loop { label, jumps: BTreeSet::new() });
        let body = self.parse_block();
        let ended = self.loops.pop().expect("the loop from above");
        let mut stmts = vec![build(body?)];
        for target in ended.jumps {
            let name = jump_to(target);
            let is = |kind| binary(BinOp::Eq, var(&name, span), int(kind, span));
            if target + 1 < self.loops.len() {
                // The loop around this one ends too.
                stmts.push(when(binary(BinOp::Neq, var(&name, span), int(0, span)), Stmt::Break { span }));
                continue;
            }
            stmts.insert(0, define(&name, int(0, span)));
            stmts.push(when(is(BREAK), Stmt::Break { span }));
            stmts.push(when(is(CONTINUE), Stmt::Continue { span }));
        }
        Ok(match stmts.len() {
            1 => stmts.remove(0),
            _ => Stmt::Block(Block { stmts, span }),
        })
    }

    /// `loop { ... }`
    pub(super) fn parse_endless_loop(&mut self, label: Option<String>) -> Result<Stmt, CompileError> {
        let span = self.advance().span;
        let invariants = self.parse_invariants()?;
        let cond = Expr { kind: ExprKind::BoolLit(true), span };
        self.loop_with_body(label, span, |body| Stmt::While { cond, invariants, body, span })
    }

    pub(super) fn parse_while_stmt(&mut self, label: Option<String>) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::While, "E0213", "expected 'while'")?.span;
        let pattern = self.parse_let_pattern()?;
        let cond = self.parse_expr_no_struct_lit()?;
        let invariants = self.parse_invariants()?;
        self.loop_with_body(label, span, |body| {
            let Some(pattern) = pattern else { return Stmt::While { cond, invariants, body, span } };
            let leave = Block { stmts: vec![Stmt::Break { span }], span };
            let ask = Stmt::Match { scrutinee: cond, arms: either(pattern, body, leave), span };
            let cond = Expr { kind: ExprKind::BoolLit(true), span };
            Stmt::While { cond, invariants, body: Block { stmts: vec![ask], span }, span }
        })
    }

    pub(super) fn parse_for_stmt(&mut self, label: Option<String>) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::For, "E0214", "expected 'for'")?.span;
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(self.peek_next_kind(), Some(TokenKind::In | TokenKind::Comma))
            || self.at_loop_tuple()
        {
            return self.parse_for_in(label, span);
        }

        let has_parens = self.eat(&TokenKind::LParen);
        let init = if self.eat(&TokenKind::Semicolon) {
            None
        } else if self.check(&TokenKind::Let) {
            Some(Box::new(self.parse_let_stmt(true)?))
        } else {
            Some(Box::new(self.parse_assign_or_expr_stmt(true)?))
        };
        let cond = match self.check(&TokenKind::Semicolon) {
            true => None,
            false => Some(self.parse_expr_no_struct_lit()?),
        };
        self.expect_kind(&TokenKind::Semicolon, "E0202", "expected ';' after for-loop condition")?;
        let no_step = match has_parens {
            true => self.check(&TokenKind::RParen),
            false => self.check(&TokenKind::LBrace) || self.check(&TokenKind::Invariant),
        };
        let step = if no_step { None } else { Some(Box::new(self.parse_assign_or_expr_stmt(false)?)) };
        if has_parens {
            self.expect_kind(&TokenKind::RParen, "E0214", "expected ')' after for-loop header")?;
        }
        let invariants = self.parse_invariants()?;
        self.loop_with_body(label, span, |body| Stmt::For { init, cond, step, invariants, body, span })
    }

    /// `for i in start..end`, `for x in list`, `for i, x in list` or
    /// `for key, value in map`.
    fn parse_for_in(&mut self, label: Option<String>, span: Span) -> Result<Stmt, CompileError> {
        let mut parts = Vec::new();
        let mut var = self.parse_loop_var(&mut parts)?;
        let mut index = None;
        if self.eat(&TokenKind::Comma) {
            index = Some(std::mem::replace(&mut var, self.parse_loop_var(&mut parts)?));
        }
        self.expect_kind(&TokenKind::In, "E0214", "expected 'in' after the loop variables")?;
        let first = self.parse_expr_no_struct_lit()?;
        if !self.check(&TokenKind::DotDot) {
            let invariants = self.parse_invariants()?;
            return self.loop_with_body(label, span, |mut body| {
                body.stmts.splice(0..0, parts);
                Stmt::ForIn { index, var, iter: first, invariants, body, span }
            });
        }
        if !parts.is_empty() {
            return Err(self.error_here("E0214", "a range gives numbers, and a tuple cannot take one"));
        }
        if index.is_some() {
            return Err(self.error_here("E0214", "a range has only one loop variable"));
        }
        self.advance();
        let inclusive = self.eat(&TokenKind::Eq);
        let end = self.parse_expr_no_struct_lit()?;
        if matches!(self.peek_kind(), TokenKind::Ident(word) if word == "step") {
            return self.parse_step(label, span, Range { var, start: first, end, inclusive });
        }
        let end = if inclusive { end.plus_one() } else { end };
        let invariants = self.parse_invariants()?;
        self.loop_with_body(label, span, |body| Stmt::ForRange { var, start: first, end, invariants, body, span })
    }

    /// `for i in 0..n step 2` or `for i in n - 1..=0 step -1`. Written out:
    /// `{ let start = a; let end = b; let step = k; prove(step > 0);
    ///    assert(end <= MAX - (step - 1));
    ///    for let i = start; i < end; i += step { ... } }`
    /// The assertion keeps `i += step` from wrapping around at the end of int.
    fn parse_step(&mut self, label: Option<String>, span: Span, range: Range) -> Result<Stmt, CompileError> {
        self.advance();
        let at = self.peek().span;
        let step = self.parse_expr_no_struct_lit()?;
        let fixed = match &step.kind {
            ExprKind::IntLit(value) => Some(*value),
            ExprKind::Unary { op: UnaryOp::Neg, expr } => match expr.kind {
                ExprKind::IntLit(value) => Some(-value),
                _ => None,
            },
            _ => None,
        };
        if fixed == Some(0) {
            return Err(CompileError::with_span("E0214", self.file, self.src, at, "a range cannot have the step 0"));
        }
        let down = fixed.is_some_and(|step| step < 0);
        let invariants = self.parse_invariants()?;

        let mut stmts = vec![define(START, range.start), define(STOP, range.end)];
        let limit = match fixed {
            Some(step) if down => int(i64::MIN - (step + i64::from(!range.inclusive)), at),
            Some(step) => int(i64::MAX - (step - i64::from(!range.inclusive)), at),
            None => {
                stmts.push(define(STEP, step.clone()));
                stmts.push(Stmt::Prove {
                    cond: binary(BinOp::Gt, var(STEP, at), int(0, at)),
                    raw_text: "step > 0".to_string(),
                    message: None,
                    failure: Some("the step of a range must be positive".to_string()),
                    span: at,
                });
                let room = binary(BinOp::Sub, int(i64::MAX, at), var(STEP, at));
                if range.inclusive { room } else { room.plus_one() }
            }
        };
        let near = if down { BinOp::Gte } else { BinOp::Lte };
        let message = "a range with a step ends too close to the last int".to_string();
        let args = vec![binary(near, var(STOP, at), limit), Expr { kind: ExprKind::StrLit(message), span: at }];
        let check = ExprKind::Call { module: None, name: "assert".to_string(), type_args: Vec::new(), args };
        stmts.push(Stmt::Expr { expr: Expr { kind: check, span: at }, span: at });
        let inside = match (down, range.inclusive) {
            (false, false) => BinOp::Lt,
            (false, true) => BinOp::Lte,
            (true, false) => BinOp::Gt,
            (true, true) => BinOp::Gte,
        };
        let name = range.var;
        let init = Some(Box::new(Stmt::Let { name: name.clone(), ty: None, init: var(START, span), span }));
        let cond = Some(binary(inside, var(&name, span), var(STOP, span)));
        let step = fixed.map_or_else(|| var(STEP, at), |step| int(step, at));
        let step = Some(Box::new(set(&name, AssignOp::AddAssign, step)));
        stmts.push(self.loop_with_body(label, span, |body| Stmt::For { init, cond, step, invariants, body, span })?);
        Ok(Stmt::Block(Block { stmts, span }))
    }
}

struct Range {
    var: String,
    start: Expr,
    end: Expr,
    inclusive: bool,
}
