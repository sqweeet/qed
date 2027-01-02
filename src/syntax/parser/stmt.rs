use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::token::TokenKind;

use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_fn_contracts(
        &mut self,
    ) -> Result<(Vec<ContractClause>, Vec<ContractClause>), CompileError> {
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        loop {
            if self.check(&TokenKind::Requires) {
                let kw_span = self.advance().span;
                let expr_start = self.peek().span.start;
                let expr = self.parse_expr_no_struct_lit()?;
                let expr_end = self.prev_span().end;
                requires.push(ContractClause {
                    expr,
                    raw_text: self.slice_raw(expr_start, expr_end),
                    span: kw_span,
                });
            } else if self.check(&TokenKind::Ensures) {
                let kw_span = self.advance().span;
                let expr_start = self.peek().span.start;
                let expr = self.parse_expr_no_struct_lit()?;
                let expr_end = self.prev_span().end;
                ensures.push(ContractClause {
                    expr,
                    raw_text: self.slice_raw(expr_start, expr_end),
                    span: kw_span,
                });
            } else {
                break;
            }
        }
        Ok((requires, ensures))
    }

    pub(super) fn parse_invariants(&mut self) -> Result<Vec<ContractClause>, CompileError> {
        let mut invs = Vec::new();
        while self.check(&TokenKind::Invariant) {
            let kw_span = self.advance().span;
            let expr_start = self.peek().span.start;
            let expr = self.parse_expr_no_struct_lit()?;
            let expr_end = self.prev_span().end;
            invs.push(ContractClause {
                expr,
                raw_text: self.slice_raw(expr_start, expr_end),
                span: kw_span,
            });
        }
        Ok(invs)
    }

    pub(super) fn parse_block(&mut self) -> Result<Block, CompileError> {
        let open_span = self.expect_kind(&TokenKind::LBrace, "E0208", "expected '{'")?.span;
        let outer = std::mem::replace(&mut self.gives_value, false);
        let stmts = self.parse_rest();
        self.gives_value = outer;
        let stmts = stmts?;
        self.expect_kind(&TokenKind::RBrace, "E0208", "expected '}'")?;
        Ok(Block {
            stmts,
            span: open_span,
        })
    }

    /// The statements up to the end of the block.
    fn parse_rest(&mut self) -> Result<Vec<Stmt>, CompileError> {
        if self.gives_value {
            return self.parse_value_stmts();
        }
        let mut stmts = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            self.parse_stmts_into(&mut stmts)?;
        }
        Ok(stmts)
    }

    /// One statement, or the several that `let (a, b) = ...;` stands for.
    pub(super) fn parse_stmts_into(&mut self, out: &mut Vec<Stmt>) -> Result<(), CompileError> {
        if self.check(&TokenKind::Let) && self.peek_next_kind() == Some(&TokenKind::LParen) {
            let span = self.advance().span;
            out.extend(self.nested(|p| p.parse_let_tuple(span))?);
        } else {
            out.push(self.parse_stmt()?);
        }
        Ok(())
    }

    pub(super) fn parse_stmt(&mut self) -> Result<Stmt, CompileError> {
        self.nested(Self::parse_stmt_inner)
    }

    fn parse_stmt_inner(&mut self) -> Result<Stmt, CompileError> {
        match self.peek_kind() {
            TokenKind::Let => self.parse_let_stmt(true),
            TokenKind::Prove => self.parse_prove_stmt(),
            TokenKind::If => self.parse_if_stmt(),
            TokenKind::Match => self.parse_match_stmt(),
            TokenKind::While => self.parse_while_stmt(None),
            TokenKind::For => self.parse_for_stmt(None),
            TokenKind::Return => self.parse_return_stmt(),
            TokenKind::Break | TokenKind::Continue => {
                let jump = self.parse_jump()?;
                self.end_stmt("expected ';' after 'break' or 'continue'")?;
                Ok(jump)
            }
            TokenKind::Ident(_) if self.peek_next_kind() == Some(&TokenKind::Colon) => self.parse_labelled_loop(),
            TokenKind::Ident(word) if word == "loop" && self.peek_next_kind() == Some(&TokenKind::LBrace) => {
                self.parse_endless_loop(None)
            }
            TokenKind::Defer => self.parse_defer_stmt(),
            TokenKind::Arena => self.parse_arena_stmt(),
            TokenKind::LBrace => Ok(Stmt::Block(self.parse_block()?)),
            _ => self.parse_assign_or_expr_stmt(true),
        }
    }

    pub(super) fn parse_expr_no_struct_lit(&mut self) -> Result<Expr, CompileError> {
        let saved = self.allow_struct_lit;
        self.allow_struct_lit = false;
        let res = self.parse_expr();
        self.allow_struct_lit = saved;
        res
    }

    fn parse_match_stmt(&mut self) -> Result<Stmt, CompileError> {
        self.parse_match(|p| {
            if p.check(&TokenKind::LBrace) {
                return p.parse_block();
            }
            let span = p.peek().span;
            let outer = std::mem::replace(&mut p.arm, p.depth + 1);
            let stmt = p.parse_stmt();
            p.arm = outer;
            Ok(Block { stmts: vec![stmt?], span })
        })
    }

    /// `;` after a statement. The only statement of a match arm may go without.
    fn end_stmt(&mut self, message: &str) -> Result<(), CompileError> {
        if !self.ends_arm() {
            self.expect_kind(&TokenKind::Semicolon, "E0202", message)?;
        }
        Ok(())
    }

    fn ends_arm(&self) -> bool {
        self.arm == self.depth && (self.check(&TokenKind::Comma) || self.check(&TokenKind::RBrace))
    }

    pub(super) fn parse_match(
        &mut self,
        mut parse_body: impl FnMut(&mut Self) -> Result<Block, CompileError>,
    ) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::Match, "E0224", "expected 'match'")?.span;
        let scrutinee = self.parse_expr_no_struct_lit()?;
        self.expect_kind(&TokenKind::LBrace, "E0224", "expected '{' after match expression")?;

        let mut arms = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            let arm_span = self.peek().span;
            let pattern = self.parse_pattern()?;
            self.expect_kind(&TokenKind::FatArrow, "E0224", "expected '=>' after match pattern")?;
            let body = parse_body(self)?;
            self.eat(&TokenKind::Comma);
            arms.push(MatchArm {
                pattern,
                body,
                span: arm_span,
            });
        }
        self.expect_kind(&TokenKind::RBrace, "E0224", "expected '}' after match arms")?;
        Ok(Stmt::Match {
            scrutinee,
            arms,
            span,
        })
    }

    pub(super) fn parse_pattern(&mut self) -> Result<MatchPattern, CompileError> {
        if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "_") {
            self.advance();
            return Ok(MatchPattern::Wildcard);
        }
        let mut parts = vec![self.parse_pattern_part()?];
        while self.eat(&TokenKind::Pipe) {
            parts.push(self.parse_pattern_part()?);
        }
        Ok(MatchPattern::Any(parts))
    }

    /// A value or `a..b`. `|` separates alternatives here; a bitwise or needs
    /// parentheses.
    fn parse_pattern_part(&mut self) -> Result<PatternPart, CompileError> {
        if let Some(deep) = self.parse_deep_pattern()? {
            return Ok(deep);
        }
        let value = self.parse_pattern_value()?;
        let is_range = self.eat(&TokenKind::DotDot);
        let inclusive = is_range && self.eat(&TokenKind::Eq);
        let end = is_range.then(|| self.parse_pattern_value()).transpose()?;
        Ok(PatternPart { value, end, inclusive, inner: None })
    }

    fn parse_prove_stmt(&mut self) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::Prove, "E0209", "expected 'prove'")?.span;
        self.expect_kind(&TokenKind::LParen, "E0209", "expected '(' after 'prove'")?;
        let expr_start = self.peek().span.start;
        let cond = self.parse_expr()?;
        let expr_end = self.prev_span().end;
        let raw_text = self.slice_raw(expr_start, expr_end);
        let message = if self.eat(&TokenKind::Comma) {
            match self.peek_kind().clone() {
                TokenKind::Str(s) => {
                    self.advance();
                    Some(s)
                }
                _ => {
                    return Err(self.error_here(
                        "E0209",
                        "expected string message as second argument to 'prove'",
                    ));
                }
            }
        } else {
            None
        };
        self.expect_kind(&TokenKind::RParen, "E0209", "expected ')' after 'prove'")?;
        self.expect_kind(&TokenKind::Semicolon, "E0202", "expected ';' after 'prove(...)'")?;
        Ok(Stmt::Prove {
            cond,
            raw_text,
            message,
            failure: None,
            span,
        })
    }

    pub(super) fn parse_let_stmt(&mut self, require_semi: bool) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::Let, "E0210", "expected 'let'")?.span;
        let next = self.peek_next_kind();
        if require_semi && matches!(next, Some(TokenKind::LParen | TokenKind::Dot | TokenKind::Pipe)) {
            return self.parse_let_else(span);
        }
        let name = self.expect_ident("E0210", "expected variable name after 'let'")?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_declared_type(false)?)
        } else {
            None
        };
        self.expect_kind(&TokenKind::Eq, "E0210", "expected '=' in variable declaration")?;
        let init = self.parse_expr()?;
        if require_semi {
            self.expect_kind(
                &TokenKind::Semicolon,
                "E0202",
                "expected ';' after variable declaration",
            )?;
        }
        Ok(Stmt::Let {
            name,
            ty,
            init,
            span,
        })
    }

    /// `let Some(x) = find() else { return; };`: the rest of the block is the
    /// arm of the pattern, so its variables live as long as any other.
    fn parse_let_else(&mut self, span: Span) -> Result<Stmt, CompileError> {
        let pattern = self.parse_pattern()?;
        self.expect_kind(&TokenKind::Eq, "E0210", "expected '=' after the pattern")?;
        let scrutinee = self.parse_expr()?;
        self.finish_let_else(pattern, scrutinee, span)
    }

    pub(super) fn finish_let_else(&mut self, pattern: MatchPattern, scrutinee: Expr, span: Span) -> Result<Stmt, CompileError> {
        self.expect_kind(&TokenKind::Else, "E0210", "a 'let' with a pattern needs an 'else' block")
            .map_err(|error| error.with_hint("write `let Some(x) = value else { return; };`, or use `if let`"))?;
        let otherwise = self.parse_block()?;
        if !otherwise.stmts.last().is_some_and(|last| self.leaves(last)) {
            let message = "this 'else' block has to leave: there is no value for the variables of the pattern";
            return Err(CompileError::with_span("E0210", self.file, self.src, otherwise.span, message)
                .with_hint("end it with 'return', 'break', 'continue' or 'panic(...)'"));
        }
        self.eat(&TokenKind::Semicolon);
        let rest = Block { stmts: self.parse_rest()?, span };
        Ok(Stmt::Match { scrutinee, arms: either(pattern, rest, otherwise), span })
    }

    pub(super) fn parse_assign_or_expr_stmt(&mut self, require_semi: bool) -> Result<Stmt, CompileError> {
        let lhs = self.parse_expr()?;
        if let Some(op) = self.eat_assign_op() {
            let span = lhs.span;
            let is_tuple = matches!(&lhs.kind, ExprKind::NewStruct { name, is_heap: false, .. } if name.starts_with(TUPLE));
            if is_tuple && op == AssignOp::Assign {
                let value = self.parse_expr()?;
                if require_semi {
                    self.end_stmt("expected ';' after assignment")?;
                }
                return self.assign_tuple(lhs, value);
            }
            let target = self.assign_target(lhs)?;
            let value = self.parse_expr()?;
            if require_semi {
                self.end_stmt("expected ';' after assignment")?;
            }
            return Ok(Stmt::Assign {
                target,
                op,
                value,
                span,
            });
        }

        let span = lhs.span;
        if require_semi {
            self.end_stmt("expected ';' after expression")?;
        }
        Ok(Stmt::Expr { expr: lhs, span })
    }

    pub(super) fn assign_target(&self, place: Expr) -> Result<AssignTarget, CompileError> {
        Ok(match place.kind {
            ExprKind::Var(name) => AssignTarget::Var(name),
            ExprKind::Index { base, index } => AssignTarget::Index { base: *base, index: *index },
            ExprKind::FieldAccess { base, field } => AssignTarget::Field { base: *base, field },
            _ => {
                return Err(CompileError::with_span("E0211", self.file, self.src, place.span, "invalid assignment target")
                    .with_hint("only variables, array elements (a[i]), and struct fields (s.f) can be assigned"));
            }
        })
    }

    fn eat_assign_op(&mut self) -> Option<AssignOp> {
        let op = match self.peek_kind() {
            TokenKind::Eq => AssignOp::Assign,
            TokenKind::PlusEq => AssignOp::AddAssign,
            TokenKind::MinusEq => AssignOp::SubAssign,
            TokenKind::StarEq => AssignOp::MulAssign,
            TokenKind::SlashEq => AssignOp::DivAssign,
            TokenKind::PercentEq => AssignOp::ModAssign,
            TokenKind::AmpEq => AssignOp::BitAndAssign,
            TokenKind::PipeEq => AssignOp::BitOrAssign,
            TokenKind::CaretEq => AssignOp::BitXorAssign,
            TokenKind::ShlEq => AssignOp::ShlAssign,
            TokenKind::ShrEq => AssignOp::ShrAssign,
            _ => return None,
        };
        self.advance();
        Some(op)
    }

    fn parse_if_stmt(&mut self) -> Result<Stmt, CompileError> {
        self.parse_if(false, |p| p.parse_block())
    }

    /// `if a { } else if let P = b { } else { }`. The branches of a value are
    /// blocks of another kind and need an `else`.
    pub(super) fn parse_if(
        &mut self,
        gives_value: bool,
        parse_body: fn(&mut Self) -> Result<Block, CompileError>,
    ) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::If, "E0212", "expected 'if'")?.span;
        let pattern = self.parse_let_pattern()?;
        let cond = self.parse_expr_no_struct_lit()?;
        let then_block = parse_body(self)?;
        let else_branch = if !self.eat(&TokenKind::Else) {
            if gives_value {
                return Err(self
                    .error_here("E0212", "an 'if' that gives a value needs an 'else'")
                    .with_hint("write `if a { x } else { y }`"));
            }
            None
        } else if self.check(&TokenKind::If) {
            Some(match self.nested(|p| p.parse_if(gives_value, parse_body))? {
                stmt @ Stmt::If { .. } => ElseBranch::ElseIf(Box::new(stmt)),
                stmt => ElseBranch::Else(Block { stmts: vec![stmt], span }),
            })
        } else {
            Some(ElseBranch::Else(parse_body(self)?))
        };
        let Some(pattern) = pattern else { return Ok(Stmt::If { cond, then_block, else_branch, span }) };
        let otherwise = match else_branch {
            None => Block { stmts: Vec::new(), span },
            Some(ElseBranch::Else(block)) => block,
            Some(ElseBranch::ElseIf(stmt)) => Block { stmts: vec![*stmt], span },
        };
        Ok(Stmt::Match { scrutinee: cond, arms: either(pattern, then_block, otherwise), span })
    }

    /// The `let P =` of `if let P = a` and `while let P = a`.
    pub(super) fn parse_let_pattern(&mut self) -> Result<Option<MatchPattern>, CompileError> {
        if !self.eat(&TokenKind::Let) {
            return Ok(None);
        }
        let pattern = self.parse_pattern()?;
        self.expect_kind(&TokenKind::Eq, "E0212", "expected '=' after the pattern")?;
        Ok(Some(pattern))
    }

    fn parse_return_stmt(&mut self) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::Return, "E0215", "expected 'return'")?.span;
        if self.ends_arm() || self.eat(&TokenKind::Semicolon) {
            return Ok(Stmt::Return { value: None, span });
        }
        let value = self.parse_expr()?;
        self.end_stmt("expected ';' after return value")?;
        Ok(Stmt::Return {
            value: Some(value),
            span,
        })
    }

    fn parse_defer_stmt(&mut self) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::Defer, "E0225", "expected 'defer'")?.span;
        let stmt = if self.check(&TokenKind::LBrace) {
            Stmt::Block(self.parse_block()?)
        } else {
            self.parse_stmt()?
        };
        Ok(Stmt::Defer {
            stmt: Box::new(stmt),
            span,
        })
    }

    fn parse_arena_stmt(&mut self) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::Arena, "E0226", "expected 'arena'")?.span;
        let name = if let TokenKind::Ident(n) = self.peek_kind().clone() {
            self.advance();
            Some(n)
        } else {
            None
        };
        let body = self.parse_block()?;
        Ok(Stmt::Arena { name, body, span })
    }
}

/// The arms of a `match` that only asks for one pattern.
pub(super) fn either(pattern: MatchPattern, then: Block, otherwise: Block) -> Vec<MatchArm> {
    let arm = |pattern, body: Block| MatchArm { pattern, span: body.span, body };
    vec![arm(pattern, then), arm(MatchPattern::Wildcard, otherwise)]
}
