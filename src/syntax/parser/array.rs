//! Inline arrays: the type `u8[16]` of a field, and lists like `[0; 16]`.
use crate::diagnostics::{CompileError, Span};
use crate::syntax::array::MAX_LEN;
use crate::syntax::ast::{Expr, ExprKind, Type};
use crate::syntax::token::TokenKind;

use super::Parser;

/// What `[value; count]` may grow to, also with lists inside of lists.
const MAX_WRITTEN: usize = 1 << 16;

impl Parser<'_> {
    /// The type of a field, a parameter or a variable. Only a field of an
    /// `extern struct` can be a `T[16]`.
    pub(super) fn parse_declared_type(&mut self, in_extern: bool) -> Result<Type, CompileError> {
        let span = self.peek().span;
        let ty = self.parse_type()?;
        if !self.check(&TokenKind::LBracket) {
            return Ok(ty);
        }
        let error = |text: String, hint: &str| {
            Err(CompileError::with_span("E0235", self.file, self.src, span, text).with_hint(hint))
        };
        if !in_extern {
            return error("a type with a length belongs into an 'extern struct'".to_string(),
                "elsewhere use a slice: the type is `T[]`, and `make T[n]` creates one");
        }
        let Some(&TokenKind::Int(len)) = self.peek_next_kind() else {
            return error("the length of an inline array is a number like 16".to_string(),
                "write `data: u8[16];`, or `data: *u8;` for a pointer to memory elsewhere");
        };
        if len < 1 || len > MAX_LEN as i64 {
            return error(format!("an inline array has 1 to {MAX_LEN} elements"),
                "for more, use a pointer and a length: `data: *T; len: int;`");
        }
        self.advance();
        self.advance();
        self.expect_kind(&TokenKind::RBracket, "E0235", "expected ']' after the length of the array")?;
        if self.check(&TokenKind::LBracket) {
            return Err(self
                .error_here("E0235", "an inline array cannot hold arrays or be the element of a slice")
                .with_hint("put the row into a struct: `extern struct Row { cells: f32[4]; }` and `rows: Row[4];`"));
        }
        self.wrap_node()?;
        Ok(Type::Generic(None, self.prelude.need_array(len as usize), vec![ty]))
    }

    /// `[value; 16]`: the same value many times. The value is written out for
    /// every element, so it may not do anything.
    pub(super) fn parse_repeated(&mut self, value: Expr, span: Span) -> Result<Vec<Expr>, CompileError> {
        let problem = |text: String, hint: &str| {
            Err(CompileError::with_span("E0235", self.file, self.src, span, text).with_hint(hint))
        };
        let len = match *self.peek_kind() {
            TokenKind::Int(len) if (1..=MAX_LEN as i64).contains(&len) => len as usize,
            _ => return problem(format!("the count in `[value; count]` is a number from 1 to {MAX_LEN}"),
                "`make T[n]` creates a slice of zeros with any length"),
        };
        let Some(size) = plain_size(&value) else {
            return problem("a repeated value has to be a number, a name or a struct of these".to_string(),
                "give the value a name first: `let x = ...;` and `[x; 16]`");
        };
        if size * len > MAX_WRITTEN {
            return problem("this list is too long to be written out".to_string(), "fill it in a loop");
        }
        self.advance();
        Ok(vec![value; len])
    }
}

/// How many expressions a value has that does nothing. `None`: it may do more.
fn plain_size(value: &Expr) -> Option<usize> {
    let inner: Vec<&Expr> = match &value.kind {
        ExprKind::IntLit(_) | ExprKind::FloatLit(_) | ExprKind::BoolLit(_) | ExprKind::Var(_) => Vec::new(),
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } | ExprKind::FieldAccess { base: expr, .. } => vec![expr],
        ExprKind::NewStruct { fields, is_heap: false, .. } => fields.iter().map(|(_, value, _)| value).collect(),
        ExprKind::ArrayLit { elems } => elems.iter().collect(),
        _ => return None,
    };
    inner.into_iter().map(plain_size).try_fold(1usize, |sum, size| Some(sum + size?))
}
