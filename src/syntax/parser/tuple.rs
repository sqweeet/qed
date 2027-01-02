//! Tuples: `(int, str)`, `(1, "a")`, `t.0`, and patterns with several parts.
//!
//! They become the generic structs of `std/tuple.qed`, and taking one apart
//! becomes plain statements, so only `match` learns something new.
use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::token::TokenKind;

use super::Parser;

const MAX_PARTS: usize = 8;

fn var(name: &str, span: Span) -> Expr {
    Expr { kind: ExprKind::Var(name.to_string()), span }
}

/// The field `at` of a tuple that must have `count` parts.
fn part(whole: &str, at: usize, count: usize, span: Span) -> Expr {
    let kind = ExprKind::FieldAccess { base: Box::new(var(whole, span)), field: format!("_{at}/{count}") };
    Expr { kind, span }
}

impl Parser<'_> {
    /// Remembers that the module needs `std/tuple` and names the struct.
    fn tuple_struct(&mut self, count: usize, span: Span) -> Result<String, CompileError> {
        if count > MAX_PARTS {
            let message = format!("a tuple has at most {MAX_PARTS} members, found {count}");
            return Err(CompileError::with_span("E0232", self.file, self.src, span, message)
                .with_hint("declare a struct: its fields have names"));
        }
        self.prelude.need_tuple(count, span);
        Ok(tuple_name(count))
    }

    fn single(&self, span: Span, what: &str) -> CompileError {
        CompileError::with_span("E0232", self.file, self.src, span, "a tuple has at least two members")
            .with_hint(format!("without the comma, `(x)` is the {what} itself"))
    }

    /// The type after `(`: `(T)` is `T`, and `(A, B)` a tuple.
    pub(super) fn parse_paren_type(&mut self) -> Result<Type, CompileError> {
        let span = self.prev_span();
        let mut parts = vec![self.parse_type()?];
        let mut comma = false;
        while self.eat(&TokenKind::Comma) {
            comma = true;
            if self.check(&TokenKind::RParen) {
                break;
            }
            parts.push(self.parse_type()?);
        }
        self.expect_kind(&TokenKind::RParen, "E0207", "expected ')' after the type")?;
        match (parts.len(), comma) {
            (1, false) => Ok(parts.remove(0)),
            (1, true) => Err(self.single(span, "type")),
            _ if parts.contains(&Type::Void) => {
                let message = "a member of a tuple cannot have type 'void'";
                Err(CompileError::with_span("E0301", self.file, self.src, span, message).with_hint("leave this member out"))
            }
            (count, _) => Ok(Type::Generic(None, self.tuple_struct(count, span)?, parts)),
        }
    }

    /// `(x)` is `x`, and `(a, b)` a tuple.
    pub(super) fn parse_paren_expr(&mut self) -> Result<Expr, CompileError> {
        let span = self.advance().span;
        let saved = std::mem::replace(&mut self.allow_struct_lit, true);
        let parts = self.parse_paren_parts();
        self.allow_struct_lit = saved;
        let (mut parts, comma) = parts?;
        self.expect_kind(&TokenKind::RParen, "E0218", "expected ')' after expression")?;
        match (parts.len(), comma) {
            (1, false) => Ok(parts.remove(0)),
            (1, true) => Err(self.single(span, "value")),
            (count, _) => {
                let name = self.tuple_struct(count, span)?;
                let fields = parts.into_iter().enumerate().map(|(i, e)| (format!("_{i}"), e.span, e));
                let fields = fields.map(|(name, span, e)| (name, e, span)).collect();
                let kind = ExprKind::NewStruct { module: None, name, type_args: Vec::new(), fields, is_heap: false };
                Ok(Expr { kind, span })
            }
        }
    }

    fn parse_paren_parts(&mut self) -> Result<(Vec<Expr>, bool), CompileError> {
        let mut parts = vec![self.parse_expr()?];
        let mut comma = false;
        while self.eat(&TokenKind::Comma) {
            comma = true;
            if self.check(&TokenKind::RParen) {
                break;
            }
            parts.push(self.parse_expr()?);
        }
        Ok((parts, comma))
    }

    /// For the `(` at this place: does it hold a comma of its own, and which
    /// token follows its `)`?
    fn look_past_parens(&self, start: usize) -> Option<(bool, &TokenKind)> {
        let mut depth = 0usize;
        let mut comma = false;
        for (at, token) in self.tokens.iter().enumerate().skip(start) {
            match token.kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        return Some((comma, &self.tokens.get(at + 1)?.kind));
                    }
                }
                TokenKind::Comma if depth == 1 => comma = true,
                TokenKind::Eof => return None,
                _ => {}
            }
        }
        None
    }

    /// `(a, b) in list` or `(a, b), n in map` after `for`.
    pub(super) fn at_loop_tuple(&self) -> bool {
        self.check(&TokenKind::LParen)
            && matches!(self.look_past_parens(self.pos), Some((true, TokenKind::In | TokenKind::Comma)))
    }

    /// `(1, _)` or `Some((a, b))` in the place of a pattern.
    pub(super) fn parse_deep_pattern(&mut self) -> Result<Option<PatternPart>, CompileError> {
        let span = self.peek().span;
        if self.check(&TokenKind::LParen) {
            if !self.look_past_parens(self.pos).is_some_and(|(comma, _)| comma) {
                return Ok(None);
            }
            self.advance();
            let mut parts = Vec::new();
            while !self.check(&TokenKind::RParen) {
                parts.push(self.nested(Self::parse_pattern)?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect_kind(&TokenKind::RParen, "E0224", "expected ')' after the parts of the pattern")?;
            if parts.len() == 1 {
                return Err(self.single(span, "pattern"));
            }
            let value = Expr { kind: ExprKind::BoolLit(true), span };
            return Ok(Some(PatternPart { value, end: None, inclusive: false, inner: Some(Inner::Tuple(parts)) }));
        }
        let Some(open) = self.payload_pattern() else { return Ok(None) };
        let name = self.expect_ident("E0224", "expected a pattern")?;
        let mut path = var(&name, span);
        while self.pos < open {
            self.expect_kind(&TokenKind::Dot, "E0224", "expected '.'")?;
            let field = self.expect_ident("E0224", "expected the name of a variant")?;
            path = Expr { kind: ExprKind::FieldAccess { base: Box::new(path), field }, span };
        }
        self.advance();
        let payload = Box::new(self.nested(Self::parse_pattern)?);
        self.expect_kind(&TokenKind::RParen, "E0224", "expected ')' after the pattern of the payload")?;
        Ok(Some(PatternPart { value: path, end: None, inclusive: false, inner: Some(Inner::Payload(payload)) }))
    }

    /// The place of the `(` in `Shape.Line((a, b))`. A payload that only gets a
    /// name is an ordinary pattern.
    fn payload_pattern(&self) -> Option<usize> {
        let kind = |at: usize| self.tokens.get(at).map(|token| &token.kind);
        let is_name = |at| matches!(kind(at), Some(TokenKind::Ident(_)));
        let mut open = self.pos + 1;
        while kind(open) == Some(&TokenKind::Dot) && is_name(open + 1) {
            open += 2;
        }
        if !is_name(self.pos) || open == self.pos + 1 || kind(open) != Some(&TokenKind::LParen) {
            return None;
        }
        let is_plain = kind(open + 1) == Some(&TokenKind::RParen)
            || is_name(open + 1) && kind(open + 2) == Some(&TokenKind::RParen);
        let (comma, next) = self.look_past_parens(open)?;
        let ends = matches!(next, TokenKind::FatArrow | TokenKind::Pipe | TokenKind::Comma | TokenKind::RParen | TokenKind::Eq);
        (!is_plain && !comma && ends).then_some(open)
    }

    /// The name of a variable that holds a tuple until it is taken apart.
    fn tuple_var(&self) -> String {
        format!("{TUPLE_VAR}{}", self.pos)
    }

    /// `let (a, (b, _)) = value;`
    pub(super) fn parse_let_tuple(&mut self, span: Span) -> Result<Vec<Stmt>, CompileError> {
        let whole = self.tuple_var();
        let pattern = self.parse_pattern()?;
        let ty = if self.eat(&TokenKind::Colon) { Some(self.parse_declared_type(false)?) } else { None };
        self.expect_kind(&TokenKind::Eq, "E0210", "expected '=' after the pattern")?;
        let init = self.parse_expr()?;
        if self.check(&TokenKind::Else) {
            return Ok(vec![self.finish_let_else(pattern, init, span)?]);
        }
        self.expect_kind(&TokenKind::Semicolon, "E0202", "expected ';' after variable declaration")?;
        let mut stmts = vec![Stmt::Let { name: whole.clone(), ty, init, span }];
        self.take_apart(&whole, &pattern, span, &mut stmts)?;
        Ok(stmts)
    }

    /// `let` for every name in the pattern of a tuple.
    fn take_apart(&self, whole: &str, pattern: &MatchPattern, span: Span, out: &mut Vec<Stmt>) -> Result<(), CompileError> {
        let refuse = |at| {
            CompileError::with_span("E0210", self.file, self.src, at, "this pattern does not fit every value")
                .with_hint("use names, `_` and nested tuples here, `match`, or `let ... = value else { return; };`")
        };
        let MatchPattern::Any(alternatives) = pattern else { return Err(refuse(span)) };
        let [PatternPart { inner: Some(Inner::Tuple(parts)), .. }] = &alternatives[..] else { return Err(refuse(span)) };
        let before = out.len();
        for (i, inside) in parts.iter().enumerate() {
            let MatchPattern::Any(alternatives) = inside else { continue };
            let [only] = &alternatives[..] else { return Err(refuse(alternatives[0].value.span)) };
            let at = only.value.span;
            let define = |name: &str| Stmt::Let { name: name.to_string(), ty: None, init: part(whole, i, parts.len(), at), span: at };
            match (&only.inner, &only.value.kind) {
                (None, ExprKind::Var(name)) if only.end.is_none() => out.push(define(name)),
                (Some(Inner::Tuple(_)), _) => {
                    let nested = format!("{whole}.{i}");
                    out.push(define(&nested));
                    self.take_apart(&nested, inside, at, out)?;
                }
                _ => return Err(refuse(at)),
            }
        }
        if out.len() == before {
            // Nothing has a name, but the number of parts still has to fit.
            out.push(Stmt::Let { name: "_".into(), ty: None, init: part(whole, 0, parts.len(), span), span });
        }
        Ok(())
    }

    /// The variable of a loop: a name, or the parts of a tuple, which the
    /// statements read at the start of every round.
    pub(super) fn parse_loop_var(&mut self, out: &mut Vec<Stmt>) -> Result<String, CompileError> {
        if !self.check(&TokenKind::LParen) {
            return self.expect_ident("E0214", "expected loop variable name");
        }
        let (name, span) = (self.tuple_var(), self.peek().span);
        let pattern = self.parse_pattern()?;
        self.take_apart(&name, &pattern, span, out)?;
        Ok(name)
    }

    /// `(a, b) = (b, a);`
    pub(super) fn assign_tuple(&mut self, target: Expr, value: Expr) -> Result<Stmt, CompileError> {
        let span = target.span;
        let ExprKind::NewStruct { fields, .. } = target.kind else { unreachable!("the caller saw a tuple") };
        let whole = self.tuple_var();
        let count = fields.len();
        let mut stmts = vec![Stmt::Let { name: whole.clone(), ty: None, init: value, span }];
        let mut stores = Vec::new();
        for (i, (_, target, at)) in fields.into_iter().enumerate() {
            let name = format!("{whole}.{i}");
            let given = part(&whole, i, count, at);
            if matches!(&target.kind, ExprKind::Var(name) if name == "_") {
                continue;
            }
            let target = self.assign_target(target)?;
            stmts.push(Stmt::Let { name: name.clone(), ty: None, init: given, span: at });
            let value = Expr { kind: ExprKind::Move(Box::new(var(&name, at))), span: at };
            stores.push(Stmt::Assign { target, op: AssignOp::Assign, value, span: at });
        }
        stmts.extend(stores);
        Ok(Stmt::Block(Block { stmts, span }))
    }
}
