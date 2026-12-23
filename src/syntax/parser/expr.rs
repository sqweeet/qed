use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::token::TokenKind;

use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_expr(&mut self) -> Result<Expr, CompileError> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_and()?;
        while self.eat(&TokenKind::OrOr) {
            let rhs = self.parse_and()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Or,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_bit_or()?;
        while self.eat(&TokenKind::AndAnd) {
            let rhs = self.parse_bit_or()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bit_or(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_bit_xor()?;
        while self.eat(&TokenKind::Pipe) {
            let rhs = self.parse_bit_xor()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitOr,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bit_xor(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_bit_and()?;
        while self.eat(&TokenKind::Caret) {
            let rhs = self.parse_bit_and()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitXor,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bit_and(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_equality()?;
        while self.eat(&TokenKind::Amp) {
            let rhs = self.parse_equality()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitAnd,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_equality(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_comparison()?;
        loop {
            let op = if self.eat(&TokenKind::EqEq) {
                BinOp::Eq
            } else if self.eat(&TokenKind::BangEq) {
                BinOp::Neq
            } else {
                break;
            };
            let rhs = self.parse_comparison()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_comparison(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_shift()?;
        loop {
            let op = if self.eat(&TokenKind::Lt) {
                BinOp::Lt
            } else if self.eat(&TokenKind::LtEq) {
                BinOp::Lte
            } else if self.eat(&TokenKind::Gt) {
                BinOp::Gt
            } else if self.eat(&TokenKind::GtEq) {
                BinOp::Gte
            } else {
                break;
            };
            let rhs = self.parse_shift()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_term()?;
        loop {
            let op = if self.eat(&TokenKind::Shl) {
                BinOp::Shl
            } else if self.eat(&TokenKind::Shr) {
                BinOp::Shr
            } else {
                break;
            };
            let rhs = self.parse_term()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_term(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_factor()?;
        loop {
            let op = if self.eat(&TokenKind::Plus) {
                BinOp::Add
            } else if self.eat(&TokenKind::Minus) {
                BinOp::Sub
            } else {
                break;
            };
            let rhs = self.parse_factor()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_factor(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_cast()?;
        loop {
            let op = if self.eat(&TokenKind::Star) {
                BinOp::Mul
            } else if self.eat(&TokenKind::Slash) {
                BinOp::Div
            } else if self.eat(&TokenKind::Percent) {
                BinOp::Mod
            } else {
                break;
            };
            let rhs = self.parse_cast()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_cast(&mut self) -> Result<Expr, CompileError> {
        let mut expr = self.parse_unary()?;
        while self.eat(&TokenKind::As) {
            let target_ty = self.parse_type()?;
            let span = expr.span;
            expr = Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(expr),
                    target_ty,
                },
                span,
            };
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<Expr, CompileError> {
        if self.check(&TokenKind::Minus) {
            let span = self.advance().span;
            let expr = self.parse_unary()?;
            return Ok(Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(expr),
                },
                span,
            });
        }
        if self.check(&TokenKind::Bang) {
            let span = self.advance().span;
            let expr = self.parse_unary()?;
            return Ok(Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(expr),
                },
                span,
            });
        }
        if self.check(&TokenKind::Tilde) {
            let span = self.advance().span;
            let expr = self.parse_unary()?;
            return Ok(Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::BitNot,
                    expr: Box::new(expr),
                },
                span,
            });
        }
        if self.check(&TokenKind::Move) {
            let span = self.advance().span;
            let expr = self.parse_unary()?;
            return Ok(Expr {
                kind: ExprKind::Move(Box::new(expr)),
                span,
            });
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<Expr, CompileError> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.eat(&TokenKind::LBracket) {
                let index = self.parse_expr()?;
                self.expect_kind(&TokenKind::RBracket, "E0216", "expected ']' after index")?;
                let span = expr.span;
                expr = Expr {
                    kind: ExprKind::Index {
                        base: Box::new(expr),
                        index: Box::new(index),
                    },
                    span,
                };
            } else if self.eat(&TokenKind::Dot) {
                let member =
                    self.expect_ident("E0217", "expected field or function name after '.'")?;
                let type_args = self.try_parse_call_type_args();
                if self.check(&TokenKind::LParen) {
                    let args = self.parse_call_args()?;
                    let span = expr.span;
                    expr = Expr {
                        kind: ExprKind::MethodCall {
                            base: Box::new(expr),
                            name: member,
                            type_args,
                            args,
                        },
                        span,
                    };
                } else {
                    let mut generic_args = type_args;
                    if generic_args.is_empty() && self.allow_struct_lit && self.check(&TokenKind::Lt) {
                        generic_args = self.try_parse_struct_literal_type_args();
                    }
                    if self.allow_struct_lit && self.check(&TokenKind::LBrace) {
                        if let ExprKind::Var(alias) = &expr.kind {
                            let module = Some(alias.clone());
                            let span = expr.span;
                            let fields = self.parse_struct_literal_fields()?;
                            expr = Expr {
                                kind: ExprKind::NewStruct {
                                    module,
                                    name: member,
                                    type_args: generic_args,
                                    fields,
                                    is_heap: false,
                                },
                                span,
                            };
                            continue;
                        }
                    }
                    let span = expr.span;
                    expr = Expr {
                        kind: ExprKind::FieldAccess {
                            base: Box::new(expr),
                            field: member,
                        },
                        span,
                    };
                }
            } else if self.check(&TokenKind::LParen) {
                let args = self.parse_call_args()?;
                let span = expr.span;
                expr = Expr {
                    kind: ExprKind::CallValue {
                        callee: Box::new(expr),
                        args,
                    },
                    span,
                };
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, CompileError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(v) => {
                self.advance();
                Ok(Expr { kind: ExprKind::IntLit(v), span: tok.span })
            }
            TokenKind::Float(v) => {
                self.advance();
                Ok(Expr { kind: ExprKind::FloatLit(v), span: tok.span })
            }
            TokenKind::True => {
                self.advance();
                Ok(Expr { kind: ExprKind::BoolLit(true), span: tok.span })
            }
            TokenKind::False => {
                self.advance();
                Ok(Expr { kind: ExprKind::BoolLit(false), span: tok.span })
            }
            TokenKind::Str(s) => {
                self.advance();
                Ok(Expr { kind: ExprKind::StrLit(s), span: tok.span })
            }
            TokenKind::FStr(raw) => {
                self.advance();
                self.parse_format_str(&raw, tok.span)
            }
            TokenKind::Null => {
                self.advance();
                Ok(Expr { kind: ExprKind::NullLit, span: tok.span })
            }
            TokenKind::New => self.parse_new_expr(),
            TokenKind::Make => self.parse_make_expr(),
            TokenKind::LBracket => self.parse_array_lit(),
            TokenKind::LParen => {
                self.advance();
                let saved = self.allow_struct_lit;
                self.allow_struct_lit = true;
                let expr = self.parse_expr();
                self.allow_struct_lit = saved;
                let expr = expr?;
                self.expect_kind(&TokenKind::RParen, "E0218", "expected ')' after expression")?;
                Ok(expr)
            }
            TokenKind::Ident(name) => {
                self.advance();
                let type_args = self.try_parse_call_type_args();
                if self.check(&TokenKind::LParen) {
                    let args = self.parse_call_args()?;
                    return Ok(Expr {
                        kind: ExprKind::Call {
                            module: None,
                            name,
                            type_args,
                            args,
                        },
                        span: tok.span,
                    });
                }
                let mut generic_args = type_args;
                if self.allow_struct_lit && generic_args.is_empty() && self.check(&TokenKind::Lt) {
                    generic_args = self.try_parse_struct_literal_type_args();
                }
                if self.allow_struct_lit && self.check(&TokenKind::LBrace) {
                    let fields = self.parse_struct_literal_fields()?;
                    return Ok(Expr {
                        kind: ExprKind::NewStruct {
                            module: None,
                            name,
                            type_args: generic_args,
                            fields,
                            is_heap: false,
                        },
                        span: tok.span,
                    });
                }
                Ok(Expr {
                    kind: ExprKind::Var(name),
                    span: tok.span,
                })
            }
            _ => Err(self.error_here("E0219", "expected expression")),
        }
    }

    fn parse_make_expr(&mut self) -> Result<Expr, CompileError> {
        let span = self.expect_kind(&TokenKind::Make, "E0220", "expected 'make'")?.span;
        let elem_ty = self.parse_type()?;
        self.expect_kind(&TokenKind::LBracket, "E0220", "expected '[' after type in 'make T[len]'")?;
        let len = self.parse_expr()?;
        self.expect_kind(&TokenKind::RBracket, "E0220", "expected ']' after slice length")?;
        Ok(Expr {
            kind: ExprKind::MakeSlice {
                elem_ty,
                len: Box::new(len),
            },
            span,
        })
    }

    fn parse_array_lit(&mut self) -> Result<Expr, CompileError> {
        let span = self.expect_kind(&TokenKind::LBracket, "E0220", "expected '['")?.span;
        let mut elems = Vec::new();
        if !self.check(&TokenKind::RBracket) {
            loop {
                elems.push(self.parse_expr()?);
                if !self.eat(&TokenKind::Comma) || self.check(&TokenKind::RBracket) {
                    break;
                }
            }
        }
        self.expect_kind(&TokenKind::RBracket, "E0220", "expected ']' after array literal")?;
        Ok(Expr {
            kind: ExprKind::ArrayLit { elems },
            span,
        })
    }

    fn parse_new_expr(&mut self) -> Result<Expr, CompileError> {
        let span = self.expect_kind(&TokenKind::New, "E0220", "expected 'new'")?.span;
        let ty = self.parse_type()?;
        if self.eat(&TokenKind::LBracket) {
            let len = self.parse_expr()?;
            self.expect_kind(
                &TokenKind::RBracket,
                "E0220",
                "expected ']' after array length in 'new T[len]'",
            )?;
            return Ok(Expr {
                kind: ExprKind::NewArray {
                    elem_ty: ty,
                    len: Box::new(len),
                },
                span,
            });
        }
        if self.check(&TokenKind::LBrace) {
            let (module, name, type_args) = match ty {
                Type::Struct(m, n) => (m, n, Vec::new()),
                Type::Generic(m, n, ta) => (m, n, ta),
                other => {
                    return Err(CompileError::with_span(
                        "E0220",
                        self.file,
                        self.src,
                        span,
                        format!("cannot initialize non-struct type '{}' with '{{ ... }}'", other),
                    ));
                }
            };
            let fields = self.parse_struct_literal_fields()?;
            return Ok(Expr {
                kind: ExprKind::NewStruct {
                    module,
                    name,
                    type_args,
                    fields,
                    is_heap: true,
                },
                span,
            });
        }
        Err(self
            .error_here("E0220", "expected '[len]' or '{ field: value }' after 'new Type'")
            .with_hint("use `new float[n]` for raw arrays, `make float[n]` for safe slices, or `new MyStruct { field: val }`"))
    }

    fn try_parse_struct_literal_type_args(&mut self) -> Vec<Type> {
        if !self.check(&TokenKind::Lt) {
            return Vec::new();
        }
        let saved_pos = self.pos;
        let saved_gt = self.pending_gt;
        if let Ok(args) = self.parse_type_args() {
            if !self.pending_gt && self.check(&TokenKind::LBrace) {
                return args;
            }
        }
        self.pos = saved_pos;
        self.pending_gt = saved_gt;
        Vec::new()
    }

    fn parse_struct_literal_fields(&mut self) -> Result<Vec<(String, Expr, Span)>, CompileError> {
        self.expect_kind(&TokenKind::LBrace, "E0220", "expected '{' in struct literal")?;
        let mut fields = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            let f_span = self.peek().span;
            let fname = self.expect_ident("E0220", "expected field name in struct literal")?;
            self.expect_kind(&TokenKind::Colon, "E0220", "expected ':' after field name")?;
            let val = self.parse_expr()?;
            fields.push((fname, val, f_span));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect_kind(&TokenKind::RBrace, "E0220", "expected '}' after struct fields")?;
        Ok(fields)
    }

    fn parse_call_args(&mut self) -> Result<Vec<Expr>, CompileError> {
        self.expect_kind(&TokenKind::LParen, "E0221", "expected '(' for function call")?;
        let mut args = Vec::new();
        if !self.check(&TokenKind::RParen) {
            loop {
                let saved = self.allow_struct_lit;
                self.allow_struct_lit = true;
                let arg = self.parse_expr();
                self.allow_struct_lit = saved;
                args.push(arg?);
                if !self.eat(&TokenKind::Comma) || self.check(&TokenKind::RParen) {
                    break;
                }
            }
        }
        self.expect_kind(&TokenKind::RParen, "E0221", "expected ')' after arguments")?;
        Ok(args)
    }

    /// Speculatively parses `<Type, ...>` when immediately followed by `(`.
    /// Restores cursor if not a generic call (so `a < b` keeps working unambiguously).
    fn try_parse_call_type_args(&mut self) -> Vec<Type> {
        if !self.check(&TokenKind::Lt) {
            return Vec::new();
        }
        let saved_pos = self.pos;
        let saved_gt = self.pending_gt;
        if let Ok(args) = self.parse_type_args() {
            if !self.pending_gt && self.check(&TokenKind::LParen) {
                return args;
            }
        }
        self.pos = saved_pos;
        self.pending_gt = saved_gt;
        Vec::new()
    }

    fn parse_format_str(&self, raw: &str, span: crate::diagnostics::Span) -> Result<Expr, CompileError> {
        let mut parts = Vec::new();
        let mut lit = String::new();
        let chars: Vec<char> = raw.chars().collect();
        let mut i = 0;

        while i < chars.len() {
            if chars[i] == '{' {
                if i + 1 < chars.len() && chars[i + 1] == '{' {
                    lit.push('{');
                    i += 2;
                    continue;
                }
                if !lit.is_empty() {
                    parts.push(FmtPart::Lit(std::mem::take(&mut lit)));
                }
                i += 1;
                let mut depth = 1usize;
                let mut in_str = false;
                let mut inner = String::new();
                while i < chars.len() && depth > 0 {
                    let c = chars[i];
                    if c == '"' {
                        in_str = !in_str;
                        inner.push(c);
                    } else if !in_str && c == '{' {
                        depth += 1;
                        inner.push(c);
                    } else if !in_str && c == '}' {
                        depth -= 1;
                        if depth > 0 {
                            inner.push(c);
                        }
                    } else {
                        inner.push(c);
                    }
                    i += 1;
                }
                if depth != 0 {
                    return Err(CompileError::with_span(
                        "E0229",
                        self.file,
                        self.src,
                        span,
                        "unclosed '{' in format string",
                    ));
                }
                let trimmed = inner.trim();
                if trimmed.is_empty() {
                    return Err(CompileError::with_span(
                        "E0229",
                        self.file,
                        self.src,
                        span,
                        "empty interpolation '{}' in format string",
                    ));
                }
                let toks = crate::syntax::lexer::Lexer::new(self.file, trimmed).tokenize()?;
                let mut sub_parser = Parser::new(self.file, trimmed, toks);
                let mut expr = sub_parser.parse_expr()?;
                if !sub_parser.is_eof() {
                    return Err(CompileError::with_span(
                        "E0229",
                        self.file,
                        self.src,
                        span,
                        format!("unexpected tokens inside format string expression '{}'", trimmed),
                    ));
                }
                expr.span = span;
                parts.push(FmtPart::Expr(expr));
            } else if chars[i] == '}' {
                if i + 1 < chars.len() && chars[i + 1] == '}' {
                    lit.push('}');
                    i += 2;
                    continue;
                }
                return Err(CompileError::with_span(
                    "E0229",
                    self.file,
                    self.src,
                    span,
                    "unmatched '}' in format string (use '}}' for a literal brace)",
                ));
            } else {
                lit.push(chars[i]);
                i += 1;
            }
        }
        if !lit.is_empty() || parts.is_empty() {
            parts.push(FmtPart::Lit(lit));
        }
        Ok(Expr {
            kind: ExprKind::FormatStr { parts },
            span,
        })
    }
}
