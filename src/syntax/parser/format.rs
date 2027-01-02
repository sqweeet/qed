use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::{Expr, ExprKind, FmtPart, FmtSpec, FmtStyle};
use crate::syntax::lexer::Lexer;
use crate::syntax::text_block::Place;

use super::Parser;

impl Parser<'_> {
    pub(super) fn parse_format_str(&mut self, raw: &str, span: Span) -> Result<Expr, CompileError> {
        let mut parts = Vec::new();
        let mut lit = String::new();
        let mut chars = raw.char_indices().peekable();
        // The token value has already been unescaped. Track its position in
        // the original literal.
        let mut place = Place::first(self.src, span);
        let mut next = |_: char| {
            let point = place;
            if place.step(self.src) == '\\' {
                place.step(self.src);
            }
            point
        };
        while let Some((at, ch)) = chars.next() {
            next(ch);
            if !matches!(ch, '{' | '}') {
                lit.push(ch);
                continue;
            }
            if chars.peek().is_some_and(|(_, c)| *c == ch) {
                chars.next();
                next(ch);
                lit.push(ch);
                continue;
            }
            if ch == '}' {
                return Err(CompileError::with_span(
                    "E0229", self.file, self.src, span,
                    "unmatched '}' in format string (use '}}' for a literal brace)",
                ));
            }
            if !lit.is_empty() {
                parts.push(FmtPart::Lit(std::mem::take(&mut lit)));
            }

            let mut depth = 1;
            let mut quote = None;
            let mut escaped = false;
            let mut in_comment = false;
            let mut positions = Vec::new();
            let mut end = at;
            // The first ':' outside of brackets starts the layout.
            let mut brackets = 0;
            let mut colon = None;
            for (i, c) in chars.by_ref() {
                // Map decoded byte boundaries, including the expression EOF
                // at '}', back to original byte offsets and character columns.
                let pos = next(c);
                positions.resize(positions.len() + c.len_utf8(), pos);
                if in_comment {
                    if c == '/' && raw.as_bytes()[i - 1] == b'*' {
                        in_comment = false;
                    }
                } else if let Some(q) = quote {
                    if escaped {
                        escaped = false;
                    } else if c == '\\' {
                        escaped = true;
                    } else if c == q {
                        quote = None;
                    }
                } else if matches!(c, '"' | '\'') {
                    quote = Some(c);
                } else if c == '/' && raw.as_bytes().get(i + 1) == Some(&b'*') {
                    in_comment = true;
                } else if matches!(c, '(' | '[') {
                    brackets += 1;
                } else if matches!(c, ')' | ']') {
                    brackets -= 1;
                } else if c == ':' && depth == 1 && brackets == 0 && colon.is_none() {
                    colon = Some(i);
                } else if c == '{' {
                    depth += 1;
                } else if c == '}' {
                    depth -= 1;
                    if depth == 0 {
                        end = i;
                        break;
                    }
                }
            }
            if depth != 0 {
                return Err(CompileError::with_span(
                    "E0229", self.file, self.src, span, "unclosed '{' in format string",
                ));
            }
            let inner = &raw[at + 1..colon.unwrap_or(end)];
            if inner.trim().is_empty() {
                return Err(CompileError::with_span(
                    "E0229", self.file, self.src, span, "empty interpolation '{}' in format string",
                ));
            }
            let locate = |s: Span| {
                let from = positions[s.start];
                Span::new(from.at, positions[s.end].at, from.line, from.col)
            };
            let original_error = |mut err: CompileError| {
                err.span = err.span.map(locate);
                let line = err.span.map_or(span.line, |s| s.line);
                err.source_line = self.src.lines().nth(line.saturating_sub(1)).map(str::to_owned);
                err
            };
            let tokens = Lexer::new(self.file, inner).tokenize().map_err(original_error)?;
            // Keep lexical spans local until parsing finishes: a nested
            // format string needs its own unescaped source for the same step.
            let mut child = Parser::with_prelude(self.file, inner, tokens, self.prelude.clone());
            child.depth = self.depth;
            child.in_format = true;
            if self.refuses_reserved {
                child.refuse_reserved_names().map_err(original_error)?;
            }
            let mut expr = child.parse_expr().map_err(original_error)?;
            if !child.is_eof() {
                return Err(CompileError::with_span(
                    "E0229", self.file, self.src, locate(child.peek().span),
                    "unexpected tokens inside format string expression",
                ));
            }
            self.height = self.height.max(child.height);
            self.prelude.merge(child.prelude, span);
            relocate(&mut expr, &locate);
            let spec = match colon {
                None => FmtSpec::default(),
                Some(colon) => parse_spec(&raw[colon + 1..end]).ok_or_else(|| {
                    let at = locate(Span::new(colon - at - 1, end - at - 1, span.line, 0));
                    CompileError::with_span("E0229", self.file, self.src, at, "invalid layout in format string")
                        .with_hint("write [<|>][0][width][.precision][x|X|b|?|,] after ':', as in {x:.2}, {n:05}, {name:<10} or {n:x}")
                })?,
            };
            parts.push(FmtPart::Expr(expr, spec));
        }
        if !lit.is_empty() || parts.is_empty() {
            parts.push(FmtPart::Lit(lit));
        }
        Ok(Expr { kind: ExprKind::FormatStr { parts }, span })
    }
}

/// `[<|>][0][width][.precision][x|X|b|?|,]`, with a width up to 999 and a precision up to 99.
fn parse_spec(text: &str) -> Option<FmtSpec> {
    let mut rest = text.trim();
    let mut spec = FmtSpec::default();
    if rest.is_empty() {
        return None;
    }
    let styles = [
        ('x', FmtStyle::Hex),
        ('X', FmtStyle::UpperHex),
        ('b', FmtStyle::Binary),
        ('?', FmtStyle::Quoted),
        (',', FmtStyle::Joined),
    ];
    if let Some((letter, style)) = styles.into_iter().find(|(letter, _)| rest.ends_with(*letter)) {
        spec.style = style;
        rest = rest.strip_suffix(letter)?;
    }
    if let Some(after) = rest.strip_prefix(['<', '>']) {
        spec.right = Some(rest.starts_with('>'));
        rest = after;
    }
    if let Some(after) = rest.strip_prefix('0') {
        spec.zeros = true;
        rest = after;
    }
    let (width, precision) = match rest.split_once('.') {
        Some((w, p)) => (w, Some(p)),
        None => (rest, None),
    };
    let number = |s: &str, digits: usize| {
        (s.len() <= digits && s.bytes().all(|b| b.is_ascii_digit())).then(|| s.parse::<u16>().ok()).flatten()
    };
    if !width.is_empty() {
        spec.width = number(width, 3)?;
    }
    if let Some(p) = precision {
        // `{x:.2f}`, as in C and Python.
        let p = p.strip_suffix('f').unwrap_or(p);
        spec.precision = Some(number(p, 2)? as u8);
    }
    // Zeros and an alignment do nothing without a width to fill.
    let fills = spec.width > 0 && !(spec.zeros && spec.right == Some(false));
    (fills || !spec.zeros && spec.right.is_none()).then_some(spec)
}

// Semantic errors can point to any descendant of an interpolation.
fn relocate(expr: &mut Expr, locate: &impl Fn(Span) -> Span) {
    expr.span = locate(expr.span);
    let rec = |e: &mut Expr| relocate(e, locate);
    match &mut expr.kind {
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } | ExprKind::Move(expr) | ExprKind::Try(expr)
        | ExprKind::FieldAccess { base: expr, .. } | ExprKind::NewArray { len: expr, .. } => rec(expr),
        ExprKind::Binary { lhs, rhs, .. } | ExprKind::Index { base: lhs, index: rhs } => {
            rec(lhs);
            rec(rhs);
        }
        ExprKind::Range { base, start, end } => {
            rec(base);
            start.iter_mut().chain(end).for_each(|e| rec(e));
        }
        ExprKind::MethodCall { base, args, .. } | ExprKind::CallValue { callee: base, args } => {
            rec(base);
            args.iter_mut().for_each(rec);
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit { elems: args } | ExprKind::MakeSlice { lens: args, .. } => args.iter_mut().for_each(rec),
        ExprKind::NewStruct { fields, .. } => {
            for (_, value, span) in fields {
                *span = locate(*span);
                rec(value);
            }
        }
        ExprKind::FormatStr { parts } => {
            for part in parts {
                if let FmtPart::Expr(e, _) = part { rec(e); }
            }
        }
        ExprKind::IntLit(_) | ExprKind::FloatLit(_) | ExprKind::StrLit(_)
        | ExprKind::BoolLit(_) | ExprKind::NullLit | ExprKind::Var(_) => {}
        ExprKind::Value(_) | ExprKind::Function { .. } => unreachable!("refused inside of a format string"),
    }
}
