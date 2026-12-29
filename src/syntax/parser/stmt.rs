use crate::diagnostics::CompileError;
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
        let mut stmts = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            stmts.push(self.parse_stmt()?);
        }
        self.expect_kind(&TokenKind::RBrace, "E0208", "expected '}'")?;
        Ok(Block {
            stmts,
            span: open_span,
        })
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
            TokenKind::While => self.parse_while_stmt(),
            TokenKind::For => self.parse_for_stmt(),
            TokenKind::Return => self.parse_return_stmt(),
            TokenKind::Break => {
                let span = self.advance().span;
                self.expect_kind(&TokenKind::Semicolon, "E0202", "expected ';' after 'break'")?;
                Ok(Stmt::Break { span })
            }
            TokenKind::Continue => {
                let span = self.advance().span;
                self.expect_kind(
                    &TokenKind::Semicolon,
                    "E0202",
                    "expected ';' after 'continue'",
                )?;
                Ok(Stmt::Continue { span })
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
            Ok(Block { stmts: vec![p.parse_stmt()?], span })
        })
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
            let pattern = if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "_") {
                self.advance();
                MatchPattern::Wildcard
            } else {
                let mut parts = vec![self.parse_pattern_part()?];
                while self.eat(&TokenKind::Pipe) {
                    parts.push(self.parse_pattern_part()?);
                }
                MatchPattern::Any(parts)
            };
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

    /// A value or `a..b`. `|` separates alternatives here; a bitwise or needs
    /// parentheses.
    fn parse_pattern_part(&mut self) -> Result<PatternPart, CompileError> {
        let value = self.parse_pattern_value()?;
        let is_range = self.eat(&TokenKind::DotDot);
        let inclusive = is_range && self.eat(&TokenKind::Eq);
        let end = is_range.then(|| self.parse_pattern_value()).transpose()?;
        Ok(PatternPart { value, end, inclusive })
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
            span,
        })
    }

    fn parse_let_stmt(&mut self, require_semi: bool) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::Let, "E0210", "expected 'let'")?.span;
        let name = self.expect_ident("E0210", "expected variable name after 'let'")?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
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

    pub(super) fn parse_assign_or_expr_stmt(&mut self, require_semi: bool) -> Result<Stmt, CompileError> {
        let lhs = self.parse_expr()?;
        if let Some(op) = self.eat_assign_op() {
            let span = lhs.span;
            let target = match lhs.kind {
                ExprKind::Var(name) => AssignTarget::Var(name),
                ExprKind::Index { base, index } => AssignTarget::Index {
                    base: *base,
                    index: *index,
                },
                ExprKind::FieldAccess { base, field } => AssignTarget::Field { base: *base, field },
                _ => {
                    return Err(CompileError::with_span(
                        "E0211",
                        self.file,
                        self.src,
                        span,
                        "invalid assignment target",
                    )
                    .with_hint(
                        "only variables, array elements (a[i]), and struct fields (s.f) can be assigned",
                    ));
                }
            };
            let value = self.parse_expr()?;
            if require_semi {
                self.expect_kind(&TokenKind::Semicolon, "E0202", "expected ';' after assignment")?;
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
            self.expect_kind(&TokenKind::Semicolon, "E0202", "expected ';' after expression")?;
        }
        Ok(Stmt::Expr { expr: lhs, span })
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
        let span = self.expect_kind(&TokenKind::If, "E0212", "expected 'if'")?.span;
        let cond = self.parse_expr_no_struct_lit()?;
        let then_block = self.parse_block()?;
        let else_branch = if self.eat(&TokenKind::Else) {
            if self.check(&TokenKind::If) {
                Some(ElseBranch::ElseIf(Box::new(self.nested(Self::parse_if_stmt)?)))
            } else {
                Some(ElseBranch::Else(self.parse_block()?))
            }
        } else {
            None
        };
        Ok(Stmt::If {
            cond,
            then_block,
            else_branch,
            span,
        })
    }

    fn parse_while_stmt(&mut self) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::While, "E0213", "expected 'while'")?.span;
        let cond = self.parse_expr_no_struct_lit()?;
        let invariants = self.parse_invariants()?;
        let body = self.parse_block()?;
        Ok(Stmt::While {
            cond,
            invariants,
            body,
            span,
        })
    }

    fn parse_for_stmt(&mut self) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::For, "E0214", "expected 'for'")?.span;

        // `for i in start..end { ... }` or `for x in arr { ... }`
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(self.peek_next_kind(), Some(TokenKind::In | TokenKind::Comma))
        {
            let mut var = self.expect_ident("E0214", "expected loop variable name")?;
            // `for i, x in arr` or `for key, value in map`
            let mut index = None;
            if self.eat(&TokenKind::Comma) {
                index = Some(std::mem::replace(&mut var, self.expect_ident("E0214", "expected loop variable name")?));
            }
            self.expect_kind(&TokenKind::In, "E0214", "expected 'in' after the loop variables")?;
            let first = self.parse_expr_no_struct_lit()?;
            if self.check(&TokenKind::DotDot) && index.is_some() {
                return Err(self.error_here("E0214", "a range has only one loop variable"));
            }
            if self.eat(&TokenKind::DotDot) {
                let inclusive = self.eat(&TokenKind::Eq);
                let mut end = self.parse_expr_no_struct_lit()?;
                if inclusive {
                    let one = Expr { kind: ExprKind::IntLit(1), span: end.span };
                    let span = end.span;
                    end = Expr { kind: ExprKind::Binary { op: BinOp::Add, lhs: Box::new(end), rhs: Box::new(one) }, span };
                }
                let invariants = self.parse_invariants()?;
                let body = self.parse_block()?;
                return Ok(Stmt::ForRange {
                    var,
                    start: first,
                    end,
                    invariants,
                    body,
                    span,
                });
            }
            let invariants = self.parse_invariants()?;
            let body = self.parse_block()?;
            return Ok(Stmt::ForIn {
                index,
                var,
                iter: first,
                invariants,
                body,
                span,
            });
        }

        let has_parens = self.eat(&TokenKind::LParen);

        let init = if self.check(&TokenKind::Semicolon) {
            self.advance();
            None
        } else if self.check(&TokenKind::Let) {
            Some(Box::new(self.parse_let_stmt(true)?))
        } else {
            Some(Box::new(self.parse_assign_or_expr_stmt(true)?))
        };

        let cond = if self.check(&TokenKind::Semicolon) {
            None
        } else {
            Some(self.parse_expr_no_struct_lit()?)
        };
        self.expect_kind(
            &TokenKind::Semicolon,
            "E0202",
            "expected ';' after for-loop condition",
        )?;

        let stop_step = if has_parens {
            self.check(&TokenKind::RParen)
        } else {
            self.check(&TokenKind::LBrace) || self.check(&TokenKind::Invariant)
        };
        let step = if stop_step {
            None
        } else {
            Some(Box::new(self.parse_assign_or_expr_stmt(false)?))
        };

        if has_parens {
            self.expect_kind(&TokenKind::RParen, "E0214", "expected ')' after for-loop header")?;
        }

        let invariants = self.parse_invariants()?;
        let body = self.parse_block()?;
        Ok(Stmt::For {
            init,
            cond,
            step,
            invariants,
            body,
            span,
        })
    }

    fn parse_return_stmt(&mut self) -> Result<Stmt, CompileError> {
        let span = self.expect_kind(&TokenKind::Return, "E0215", "expected 'return'")?.span;
        if self.eat(&TokenKind::Semicolon) {
            return Ok(Stmt::Return { value: None, span });
        }
        let value = self.parse_expr()?;
        self.expect_kind(&TokenKind::Semicolon, "E0202", "expected ';' after return value")?;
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
