use crate::diagnostics::{CompileError, Span};
use crate::syntax::token::{Token, TokenKind};

pub struct Lexer<'a> {
    pub(super) file: &'a str,
    pub(super) src: &'a str,
    bytes: &'a [u8],
    pub(super) pos: usize,
    line: usize,
    col: usize,
}

impl<'a> Lexer<'a> {
    pub fn new(file: &'a str, src: &'a str) -> Self {
        Self {
            file,
            src,
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
        }
    }

    pub fn tokenize(mut self) -> Result<Vec<Token>, CompileError> {
        let mut tokens = Vec::new();
        loop {
            self.skip_whitespace_and_comments()?;
            let start = self.pos;
            let line = self.line;
            let col = self.col;

            let Some(b) = self.peek() else {
                tokens.push(Token {
                    kind: TokenKind::Eof,
                    span: Span::new(start, start, line, col),
                });
                break;
            };

            let kind = match b {
                b'(' => { self.advance(); TokenKind::LParen }
                b')' => { self.advance(); TokenKind::RParen }
                b'{' => { self.advance(); TokenKind::LBrace }
                b'}' => { self.advance(); TokenKind::RBrace }
                b'[' => { self.advance(); TokenKind::LBracket }
                b']' => { self.advance(); TokenKind::RBracket }
                b',' => { self.advance(); TokenKind::Comma }
                b';' => { self.advance(); TokenKind::Semicolon }
                b':' => { self.advance(); TokenKind::Colon }
                b'.' => {
                    self.advance();
                    match (self.eat(b'.'), self.peek()) {
                        (true, Some(b'.')) => { self.eat(b'.'); TokenKind::Ellipsis }
                        (true, _) => TokenKind::DotDot,
                        _ => TokenKind::Dot,
                    }
                }
                b'%' => {
                    self.advance();
                    if self.eat(b'=') { TokenKind::PercentEq } else { TokenKind::Percent }
                }
                b'~' => { self.advance(); TokenKind::Tilde }
                b'?' => { self.advance(); TokenKind::Question }
                b'+' => {
                    self.advance();
                    if self.eat(b'=') { TokenKind::PlusEq } else { TokenKind::Plus }
                }
                b'-' => {
                    self.advance();
                    if self.eat(b'>') { TokenKind::Arrow }
                    else if self.eat(b'=') { TokenKind::MinusEq }
                    else { TokenKind::Minus }
                }
                b'*' => {
                    self.advance();
                    if self.eat(b'=') { TokenKind::StarEq } else { TokenKind::Star }
                }
                b'/' => {
                    self.advance();
                    if self.eat(b'=') { TokenKind::SlashEq } else { TokenKind::Slash }
                }
                b'^' => {
                    self.advance();
                    if self.eat(b'=') { TokenKind::CaretEq } else { TokenKind::Caret }
                }
                b'=' => {
                    self.advance();
                    if self.eat(b'=') { TokenKind::EqEq }
                    else if self.eat(b'>') { TokenKind::FatArrow }
                    else { TokenKind::Eq }
                }
                b'!' => {
                    self.advance();
                    if self.eat(b'=') { TokenKind::BangEq } else { TokenKind::Bang }
                }
                b'<' => {
                    self.advance();
                    if self.eat(b'<') {
                        if self.eat(b'=') { TokenKind::ShlEq } else { TokenKind::Shl }
                    } else if self.eat(b'=') {
                        TokenKind::LtEq
                    } else {
                        TokenKind::Lt
                    }
                }
                b'>' => {
                    self.advance();
                    if self.eat(b'>') {
                        if self.eat(b'=') { TokenKind::ShrEq } else { TokenKind::Shr }
                    } else if self.eat(b'=') {
                        TokenKind::GtEq
                    } else {
                        TokenKind::Gt
                    }
                }
                b'&' => {
                    self.advance();
                    if self.eat(b'&') { TokenKind::AndAnd }
                    else if self.eat(b'=') { TokenKind::AmpEq }
                    else { TokenKind::Amp }
                }
                b'|' => {
                    self.advance();
                    if self.eat(b'|') { TokenKind::OrOr }
                    else if self.eat(b'=') { TokenKind::PipeEq }
                    else { TokenKind::Pipe }
                }
                b'"' => self.lex_string(start, line, col)?,
                b'f' if self.peek_next() == Some(b'"') => {
                    self.advance(); // consume 'f'
                    match self.lex_string(start, line, col)? {
                        TokenKind::Str(s) => TokenKind::FStr(s),
                        other => other,
                    }
                }
                b'\'' => self.lex_char(start, line, col)?,
                b'0'..=b'9' => {
                    // `t.0.1` has two positions and no float.
                    let is_position = matches!(tokens.last(), Some(Token { kind: TokenKind::Dot, .. }));
                    self.lex_number(start, line, col, is_position)?
                }
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.lex_ident(start),
                _ => {
                    let ch = self.src[self.pos..].chars().next().unwrap();
                    self.advance_char();
                    return Err(CompileError::with_span(
                        "E0100", self.file, self.src, Span::new(start, self.pos, line, col),
                        format!("unexpected character '{}'", ch),
                    ));
                }
            };

            tokens.push(Token {
                kind,
                span: Span::new(start, self.pos, line, col),
            });
        }
        Ok(tokens)
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek_next(&self) -> Option<u8> {
        self.bytes.get(self.pos + 1).copied()
    }

    fn advance(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        if b == b'\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(b)
    }

    pub(super) fn advance_char(&mut self) -> Option<char> {
        let ch = self.src[self.pos..].chars().next()?;
        self.pos += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(ch)
    }

    fn eat(&mut self, expected: u8) -> bool {
        if self.peek() == Some(expected) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn skip_whitespace_and_comments(&mut self) -> Result<(), CompileError> {
        loop {
            while let Some(b) = self.peek() {
                if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                    self.advance();
                } else {
                    break;
                }
            }
            if self.peek() == Some(b'/') && self.peek_next() == Some(b'/') {
                while let Some(ch) = self.advance_char() {
                    if ch == '\n' { break; }
                }
                continue;
            }
            if self.peek() == Some(b'/') && self.peek_next() == Some(b'*') {
                let start = self.pos;
                let line = self.line;
                let col = self.col;
                self.advance();
                self.advance();
                let mut closed = false;
                while self.pos < self.bytes.len() {
                    if self.peek() == Some(b'*') && self.peek_next() == Some(b'/') {
                        self.advance();
                        self.advance();
                        closed = true;
                        break;
                    }
                    self.advance_char();
                }
                if !closed {
                    return Err(CompileError::with_span(
                        "E0103", self.file, self.src, Span::new(start, self.pos, line, col),
                        "unterminated block comment",
                    ).with_hint("close the comment with '*/'"));
                }
                continue;
            }
            break;
        }
        Ok(())
    }

    fn lex_char(&mut self, start: usize, line: usize, col: usize) -> Result<TokenKind, CompileError> {
        self.advance(); // opening '\''
        let Some(ch) = self.advance_char() else {
            return Err(CompileError::with_span(
                "E0108", self.file, self.src, Span::new(start, self.pos, line, col),
                "unterminated character literal",
            ));
        };
        let byte_val: i64 = if ch == '\\' {
            let Some(esc) = self.advance_char() else {
                return Err(CompileError::with_span(
                    "E0108", self.file, self.src, Span::new(start, self.pos, line, col),
                    "unterminated character literal",
                ));
            };
            match esc {
                'n' => b'\n' as i64,
                't' => b'\t' as i64,
                'r' => b'\r' as i64,
                '\\' => b'\\' as i64,
                '\'' => b'\'' as i64,
                '"' => b'"' as i64,
                '0' => 0,
                other => {
                    return Err(CompileError::with_span(
                        "E0105", self.file, self.src, Span::new(start, self.pos, line, col),
                        format!("unknown escape sequence '\\{}'", other),
                    ));
                }
            }
        } else {
            ch as i64
        };
        if !self.eat(b'\'') {
            return Err(CompileError::with_span(
                "E0108", self.file, self.src, Span::new(start, self.pos, line, col),
                "expected closing '\'' for character literal",
            ));
        }
        Ok(TokenKind::Int(byte_val))
    }

    fn lex_string(&mut self, start: usize, line: usize, col: usize) -> Result<TokenKind, CompileError> {
        if self.at_text_block() {
            return self.lex_text_block(start, line, col).map(TokenKind::Str);
        }
        self.advance();
        let mut out = String::new();
        while let Some(ch) = self.advance_char() {
            match ch {
                '"' => return Ok(TokenKind::Str(out)),
                '\\' => {
                    let Some(esc) = self.advance_char() else {
                        return Err(CompileError::with_span(
                            "E0104", self.file, self.src, Span::new(start, self.pos, line, col),
                            "unterminated string literal",
                        ));
                    };
                    let Some(ch) = unescape(esc) else {
                        return Err(CompileError::with_span(
                            "E0105", self.file, self.src, Span::new(start, self.pos, line, col),
                            format!("unknown escape sequence '\\{}'", esc),
                        ));
                    };
                    out.push(ch);
                }
                '\n' => {
                    return Err(CompileError::with_span(
                        "E0104", self.file, self.src, Span::new(start, self.pos, line, col),
                        "unterminated string literal",
                    )
                    .with_hint("a text of several lines stands between \"\"\" and \"\"\""));
                }
                c => out.push(c),
            }
        }
        Err(CompileError::with_span(
            "E0104", self.file, self.src, Span::new(start, self.pos, line, col),
            "unterminated string literal",
        ))
    }

    fn lex_number(
        &mut self,
        start: usize,
        line: usize,
        col: usize,
        is_position: bool,
    ) -> Result<TokenKind, CompileError> {
        // Hex: 0x... or Binary: 0b...
        if self.peek() == Some(b'0') && matches!(self.peek_next(), Some(b'x' | b'X' | b'b' | b'B')) {
            self.advance();
            let prefix = self.advance().unwrap();
            let radix = if matches!(prefix, b'x' | b'X') { 16 } else { 2 };
            let dig_start = self.pos;
            while let Some(b) = self.peek() {
                let ok = if radix == 16 {
                    b.is_ascii_hexdigit() || b == b'_'
                } else {
                    b == b'0' || b == b'1' || b == b'_'
                };
                if ok { self.advance(); } else { break; }
            }
            let clean: String = self.src[dig_start..self.pos].chars().filter(|&c| c != '_').collect();
            if clean.is_empty() {
                return Err(CompileError::with_span(
                    "E0107", self.file, self.src, Span::new(start, self.pos, line, col),
                    "expected digits after numeric prefix",
                ));
            }
            let val = u64::from_str_radix(&clean, radix).map_err(|_| {
                CompileError::with_span(
                    "E0107", self.file, self.src, Span::new(start, self.pos, line, col),
                    format!("integer literal '{}' out of 64-bit range", &self.src[start..self.pos]),
                )
            })? as i64;
            return Ok(TokenKind::Int(val));
        }

        let mut is_float = false;
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() || b == b'_' { self.advance(); } else { break; }
        }
        if !is_position && self.peek() == Some(b'.') && self.peek_next().is_some_and(|n| n.is_ascii_digit()) {
            is_float = true;
            self.advance();
            while let Some(b) = self.peek() {
                if b.is_ascii_digit() || b == b'_' { self.advance(); } else { break; }
            }
        }
        if matches!(self.peek(), Some(b'e') | Some(b'E')) {
            is_float = true;
            self.advance();
            if matches!(self.peek(), Some(b'+') | Some(b'-')) { self.advance(); }
            let exp_start = self.pos;
            while let Some(b) = self.peek() {
                if b.is_ascii_digit() || b == b'_' { self.advance(); } else { break; }
            }
            if self.pos == exp_start {
                return Err(CompileError::with_span(
                    "E0106", self.file, self.src, Span::new(start, self.pos, line, col),
                    "expected digits in float exponent",
                ));
            }
        }

        let raw = &self.src[start..self.pos];
        let clean: String = raw.chars().filter(|&c| c != '_').collect();
        if is_float {
            let val = clean.parse::<f64>().map_err(|_| {
                CompileError::with_span(
                    "E0106", self.file, self.src, Span::new(start, self.pos, line, col),
                    format!("invalid float literal '{}'", raw),
                )
            })?;
            Ok(TokenKind::Float(val))
        } else {
            let val = clean.parse::<u64>().map_err(|_| {
                CompileError::with_span(
                    "E0107", self.file, self.src, Span::new(start, self.pos, line, col),
                    format!("integer literal '{}' out of 64-bit range", raw),
                )
            })?;
            Ok(i64::try_from(val).map_or(TokenKind::BigInt(val), TokenKind::Int))
        }
    }

    fn lex_ident(&mut self, start: usize) -> TokenKind {
        while let Some(b) = self.peek() {
            if b.is_ascii_alphanumeric() || b == b'_' { self.advance(); } else { break; }
        }
        match &self.src[start..self.pos] {
            "fn" => TokenKind::Fn,
            "extern" => TokenKind::Extern,
            "struct" => TokenKind::Struct,
            "enum" => TokenKind::Enum,
            "const" => TokenKind::Const,
            "match" => TokenKind::Match,
            "let" => TokenKind::Let,
            "if" => TokenKind::If,
            "else" => TokenKind::Else,
            "while" => TokenKind::While,
            "for" => TokenKind::For,
            "return" => TokenKind::Return,
            "break" => TokenKind::Break,
            "continue" => TokenKind::Continue,
            "import" => TokenKind::Import,
            "as" => TokenKind::As,
            "new" => TokenKind::New,
            "make" => TokenKind::Make,
            "null" => TokenKind::Null,
            "true" => TokenKind::True,
            "false" => TokenKind::False,
            "test" => TokenKind::Test,
            "requires" => TokenKind::Requires,
            "ensures" => TokenKind::Ensures,
            "invariant" => TokenKind::Invariant,
            "prove" => TokenKind::Prove,
            "defer" => TokenKind::Defer,
            "arena" => TokenKind::Arena,
            "move" => TokenKind::Move,
            "own" => TokenKind::Own,
            "impl" => TokenKind::Impl,
            "in" => TokenKind::In,
            text => TokenKind::Ident(text.to_string()),
        }
    }
}

pub(super) fn unescape(ch: char) -> Option<char> {
    Some(match ch {
        'n' => '\n',
        't' => '\t',
        'r' => '\r',
        '0' => '\0',
        '\\' | '"' => ch,
        _ => return None,
    })
}
