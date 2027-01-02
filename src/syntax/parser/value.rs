//! `if` and `match` in the place of an expression.
//!
//! They become the ordinary statements. A branch ends with `Stmt::Yield`,
//! which names its value, or leaves with `return`, `break` or `continue`.
use crate::diagnostics::CompileError;
use crate::syntax::ast::*;
use crate::syntax::token::TokenKind;

use super::Parser;

impl Parser<'_> {
    /// `if a { x } else { y }` or `match a { P => x, _ => { f(); y } }`.
    pub(super) fn parse_value(&mut self) -> Result<Expr, CompileError> {
        if self.in_format {
            return Err(self
                .error_here("E0229", "'if' and 'match' cannot be written inside a format string")
                .with_hint("bind the value to a variable first"));
        }
        let span = self.peek().span;
        let saved = std::mem::replace(&mut self.allow_struct_lit, true);
        let stmt = self.nested(|p| if p.check(&TokenKind::If) { p.parse_if(true, |p| p.parse_value_block()) } else { p.parse_match_value() });
        self.allow_struct_lit = saved;
        Ok(Expr { kind: ExprKind::Value(Box::new(stmt?)), span })
    }

    /// `fn(a: int, b: int) -> int { return b - a; }` or `fn(...) -> int => b - a`.
    pub(super) fn parse_function_value(&mut self) -> Result<Expr, CompileError> {
        if self.in_format {
            return Err(self
                .error_here("E0229", "a function cannot be written inside a format string")
                .with_hint("bind it to a variable first"));
        }
        let span = self.expect_kind(&TokenKind::Fn, "E0205", "expected 'fn'")?.span;
        if matches!(self.peek_kind(), TokenKind::Ident(_)) {
            return Err(self
                .error_here("E0205", "a function inside another one has no name of its own")
                .with_hint("write `let name = fn(...) -> ... { ... };`, or move it out"));
        }
        let saved = std::mem::replace(&mut self.allow_struct_lit, true);
        let loops = std::mem::take(&mut self.loops);
        let function = self.nested(|p| {
            let params = p.parse_params(None)?;
            let return_type = if p.eat(&TokenKind::Arrow) { p.parse_type()? } else { Type::Void };
            let (requires, ensures) = p.parse_fn_contracts()?;
            let body = if p.eat(&TokenKind::FatArrow) {
                let value = p.parse_expr()?;
                let span = value.span;
                let stmt = match return_type {
                    Type::Void => Stmt::Expr { expr: value, span },
                    _ => Stmt::Return { value: Some(value), span },
                };
                Block { stmts: vec![stmt], span }
            } else {
                p.parse_block()?
            };
            let name = String::new();
            Ok(FunctionDecl { strict: p.strict, name, type_params: Vec::new(), bounds: Vec::new(), params, return_type, requires, ensures, body, span })
        });
        self.loops = loops;
        self.allow_struct_lit = saved;
        Ok(Expr { kind: ExprKind::Function { function: Box::new(function?), is_move: false }, span })
    }

    fn parse_match_value(&mut self) -> Result<Stmt, CompileError> {
        self.parse_match(|p| {
            let span = p.peek().span;
            match p.peek_kind() {
                TokenKind::LBrace => p.parse_value_block(),
                TokenKind::Return => {
                    p.advance();
                    let ends = p.check(&TokenKind::Comma) || p.check(&TokenKind::Semicolon) || p.check(&TokenKind::RBrace);
                    let value = if ends { None } else { Some(p.parse_expr()?) };
                    p.eat(&TokenKind::Semicolon);
                    Ok(Block { stmts: vec![Stmt::Return { value, span }], span })
                }
                TokenKind::Break | TokenKind::Continue => {
                    let jump = p.parse_jump()?;
                    p.eat(&TokenKind::Semicolon);
                    Ok(Block { stmts: vec![jump], span })
                }
                _ => {
                    let value = p.parse_expr()?;
                    if !p.check(&TokenKind::Comma) && !p.check(&TokenKind::RBrace) {
                        return Err(p.error_here("E0224", "expected ',' after the value of a match arm"));
                    }
                    Ok(Block { stmts: vec![Stmt::Yield { value, span }], span })
                }
            }
        })
    }

    /// `{ statements; value }`
    fn parse_value_block(&mut self) -> Result<Block, CompileError> {
        let open = self.expect_kind(&TokenKind::LBrace, "E0208", "expected '{'")?.span;
        let outer = std::mem::replace(&mut self.gives_value, true);
        let stmts = self.parse_value_stmts();
        self.gives_value = outer;
        let stmts = stmts?;
        let close = self.expect_kind(&TokenKind::RBrace, "E0208", "expected '}'")?.span;
        if !stmts.last().is_some_and(|last| self.leaves(last)) {
            return Err(CompileError::with_span("E0231", self.file, self.src, close, "this branch gives no value")
                .with_hint("end it with an expression without ';', or leave with 'return', 'break', 'continue' or 'panic(...)'"));
        }
        Ok(Block { stmts, span: open })
    }

    pub(super) fn parse_value_stmts(&mut self) -> Result<Vec<Stmt>, CompileError> {
        let mut stmts = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            let span = self.peek().span;
            let nested = matches!(self.peek_kind(), TokenKind::If | TokenKind::Match);
            if nested && !self.ends_block() || self.starts_statement() {
                self.parse_stmts_into(&mut stmts)?;
                continue;
            }
            match self.nested(|p| p.parse_assign_or_expr_stmt(false))? {
                Stmt::Expr { expr, .. } if self.check(&TokenKind::RBrace) => {
                    stmts.push(Stmt::Yield { value: expr, span });
                }
                stmt => {
                    self.expect_kind(&TokenKind::Semicolon, "E0202", "expected ';' after a statement")?;
                    stmts.push(stmt);
                }
            }
        }
        Ok(stmts)
    }

    pub(super) fn leaves(&self, stmt: &Stmt) -> bool {
        leaves(stmt, false) || leaves(stmt, true) && !self.has_own_panic()
    }

    /// Does the module give the name `panic` to something of its own?
    fn has_own_panic(&self) -> bool {
        let is_name = |kind: &TokenKind| matches!(kind, TokenKind::Ident(name) if name == PANIC);
        self.tokens.windows(2).any(|pair| {
            let (first, second) = (&pair[0].kind, &pair[1].kind);
            is_name(first) && *second != TokenKind::LParen || *first == TokenKind::Fn && is_name(second)
        })
    }

    fn starts_statement(&self) -> bool {
        use TokenKind::*;
        let next = self.peek_next_kind();
        if let Ident(word) = self.peek_kind() {
            return next == Some(&Colon) || word == "loop" && next == Some(&LBrace);
        }
        matches!(self.peek_kind(), Let | Prove | While | For | Return | Break | Continue | Defer | Arena | LBrace)
    }

    /// Is the `if` or `match` at this place the last thing in its block?
    fn ends_block(&self) -> bool {
        let is_if = self.check(&TokenKind::If);
        let mut depth = 0usize;
        let mut rest = self.tokens[self.pos..].iter().map(|t| &t.kind).peekable();
        while let Some(kind) = rest.next() {
            match kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket => depth = depth.saturating_sub(1),
                TokenKind::RBrace => {
                    depth = depth.saturating_sub(1);
                    // `if if a { b } else { c } { ... }`: only the condition ended.
                    let goes_on = match rest.peek() {
                        Some(TokenKind::Else) => is_if,
                        Some(TokenKind::LBrace) => true,
                        _ => false,
                    };
                    if depth == 0 && !goes_on {
                        return rest.peek() == Some(&&TokenKind::RBrace);
                    }
                }
                _ => {}
            }
        }
        false
    }
}

/// The statement gives a value, or control never gets past it.
fn leaves(stmt: &Stmt, panics: bool) -> bool {
    let leaves = |stmt: &Stmt| leaves(stmt, panics);
    let block = |b: &Block| b.stmts.last().is_some_and(leaves);
    match stmt {
        Stmt::Expr { expr, .. } => panics && matches!(&expr.kind, ExprKind::Call { module: None, name, .. } if name == PANIC),
        Stmt::Yield { .. } | Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => true,
        Stmt::Block(body) | Stmt::Arena { body, .. } => block(body),
        Stmt::If { then_block, else_branch, .. } => {
            block(then_block)
                && match else_branch {
                    Some(ElseBranch::Else(b)) => block(b),
                    Some(ElseBranch::ElseIf(s)) => leaves(s),
                    None => false,
                }
        }
        Stmt::Match { arms, .. } => !arms.is_empty() && arms.iter().all(|arm| block(&arm.body)),
        _ => false,
    }
}
