use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::token::TokenKind;

use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_expr(&mut self) -> Result<Expr, CompileError> {
        self.nested(|p| p.parse_binary(1))
    }

    /// An expression without `|` and what binds weaker, unless in parentheses.
    pub(super) fn parse_pattern_value(&mut self) -> Result<Expr, CompileError> {
        self.nested(|p| p.parse_binary(6))
    }

    // Precedence climbing keeps recursion bounded by the number of
    // precedence levels even on long left-associative operator chains.
    fn parse_binary(&mut self, minimum: u8) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_cast()?;
        loop {
            let (op, precedence) = match self.peek_kind() {
                TokenKind::OrOr => (BinOp::Or, 1),
                TokenKind::AndAnd => (BinOp::And, 2),
                TokenKind::Pipe => (BinOp::BitOr, 5),
                TokenKind::Caret => (BinOp::BitXor, 6),
                TokenKind::Amp => (BinOp::BitAnd, 7),
                TokenKind::EqEq => (BinOp::Eq, 3),
                TokenKind::BangEq => (BinOp::Neq, 3),
                TokenKind::Lt => (BinOp::Lt, 4),
                TokenKind::LtEq => (BinOp::Lte, 4),
                TokenKind::Gt => (BinOp::Gt, 4),
                TokenKind::GtEq => (BinOp::Gte, 4),
                TokenKind::Shl => (BinOp::Shl, 8),
                TokenKind::Shr => (BinOp::Shr, 8),
                TokenKind::Plus => (BinOp::Add, 9),
                TokenKind::Minus => (BinOp::Sub, 9),
                TokenKind::Star => (BinOp::Mul, 10),
                TokenKind::Slash => (BinOp::Div, 10),
                TokenKind::Percent => (BinOp::Mod, 10),
                _ => break,
            };
            if precedence < minimum {
                break;
            }
            self.advance();
            let rhs = self.nested(|p| p.parse_binary(precedence + 1))?;
            self.wrap_node()?;
            let span = lhs.span;
            lhs = Expr {
                kind: ExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) },
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_cast(&mut self) -> Result<Expr, CompileError> {
        let mut expr = self.parse_unary()?;
        while self.eat(&TokenKind::As) {
            let target_ty = self.parse_type()?;
            self.wrap_node()?;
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
            let number = self.peek().clone();
            let expr = self.nested(Self::parse_unary)?;
            // Without its sign the smallest `int` is a `u64`. A method call
            // behind the number belongs to the number, so nothing may follow.
            if number.kind == TokenKind::BigInt(i64::MIN.unsigned_abs())
                && matches!(&expr.kind, ExprKind::Cast { expr: bits, .. }
                    if bits.span == number.span && matches!(bits.kind, ExprKind::IntLit(_)))
            {
                return Ok(Expr { kind: ExprKind::IntLit(i64::MIN), span });
            }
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
            let expr = self.nested(Self::parse_unary)?;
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
            let expr = self.nested(Self::parse_unary)?;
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
            let expr = self.nested(Self::parse_unary)?;
            if let ExprKind::Function { function, .. } = expr.kind {
                return Ok(Expr { kind: ExprKind::Function { function, is_move: true }, span });
            }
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
                let start = if self.check(&TokenKind::DotDot) { None } else { Some(self.parse_expr()?) };
                let span = expr.span;
                if self.eat(&TokenKind::DotDot) {
                    let inclusive = self.eat(&TokenKind::Eq);
                    let end = if self.check(&TokenKind::RBracket) { None } else { Some(self.parse_expr()?) };
                    self.expect_kind(&TokenKind::RBracket, "E0216", "expected ']' after the range")?;
                    let end = end.map(|end| if inclusive { end.plus_one() } else { end });
                    let (base, start, end) = (Box::new(expr), start.map(Box::new), end.map(Box::new));
                    expr = Expr { kind: ExprKind::Range { base, start, end }, span };
                    self.wrap_node()?;
                    continue;
                }
                let index = start.expect("an index or a range");
                self.expect_kind(&TokenKind::RBracket, "E0216", "expected ']' after index")?;
                expr = Expr {
                    kind: ExprKind::Index {
                        base: Box::new(expr),
                        index: Box::new(index),
                    },
                    span,
                };
            } else if self.eat(&TokenKind::Dot) {
                if let TokenKind::Int(at) = *self.peek_kind() {
                    self.advance();
                    let span = expr.span;
                    expr = Expr { kind: ExprKind::FieldAccess { base: Box::new(expr), field: format!("_{at}") }, span };
                    self.wrap_node()?;
                    continue;
                }
                let member =
                    self.expect_member("E0217", "expected field or function name after '.'")?;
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
                            self.wrap_node()?;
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
            } else if self.check(&TokenKind::Question) {
                // Errors point at the operator.
                let span = self.advance().span;
                expr = Expr { kind: ExprKind::Try(Box::new(expr)), span };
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
            self.wrap_node()?;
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
            TokenKind::BigInt(v) => {
                self.advance();
                let bits = Expr { kind: ExprKind::IntLit(v as i64), span: tok.span };
                let kind = ExprKind::Cast { expr: Box::new(bits), target_ty: Type::Narrow(Narrow::U64) };
                Ok(Expr { kind, span: tok.span })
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
            TokenKind::If | TokenKind::Match => self.parse_value(),
            TokenKind::Fn => self.parse_function_value(),
            TokenKind::LBracket => self.parse_array_lit(),
            TokenKind::LParen => self.parse_paren_expr(),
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
        let mut lens = Vec::new();
        while lens.is_empty() || self.check(&TokenKind::LBracket) {
            self.expect_kind(&TokenKind::LBracket, "E0220", "expected '[' after type in 'make T[len]'")?;
            lens.push(self.parse_expr()?);
            self.expect_kind(&TokenKind::RBracket, "E0220", "expected ']' after slice length")?;
        }
        Ok(Expr { kind: ExprKind::MakeSlice { elem_ty, lens }, span })
    }

    fn parse_array_lit(&mut self) -> Result<Expr, CompileError> {
        let span = self.expect_kind(&TokenKind::LBracket, "E0220", "expected '['")?.span;
        let mut elems = Vec::new();
        if !self.check(&TokenKind::RBracket) {
            loop {
                elems.push(self.parse_expr()?);
                if elems.len() == 1 && self.eat(&TokenKind::Semicolon) {
                    elems = self.parse_repeated(elems.remove(0), span)?;
                    break;
                }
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
        let saved_height = self.height;
        if let Ok(args) = self.parse_type_args() {
            if !self.pending_gt && self.check(&TokenKind::LBrace) {
                return args;
            }
        }
        self.pos = saved_pos;
        self.pending_gt = saved_gt;
        self.height = saved_height;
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
        let saved_height = self.height;
        if let Ok(args) = self.parse_type_args() {
            if !self.pending_gt && self.check(&TokenKind::LParen) {
                return args;
            }
        }
        self.pos = saved_pos;
        self.pending_gt = saved_gt;
        self.height = saved_height;
        Vec::new()
    }
}
