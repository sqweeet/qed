//! `"""` strings, which may have several lines.
//!
//! The line breaks next to the quotes do not belong to the text, and neither
//! does the indentation that all lines have in common.
use crate::diagnostics::{CompileError, Span};

use super::lexer::{unescape, Lexer};

const QUOTES: &str = "\"\"\"";

impl Lexer<'_> {
    pub(super) fn at_text_block(&self) -> bool {
        self.src[self.pos..].starts_with(QUOTES)
    }

    pub(super) fn lex_text_block(&mut self, start: usize, line: usize, col: usize) -> Result<String, CompileError> {
        let fail = |lexer: &Self, code, message: String| {
            CompileError::with_span(code, lexer.file, lexer.src, Span::new(start, lexer.pos, line, col), message)
        };
        let mut place = Place { at: self.pos + QUOTES.len(), line, col, margin: 0 };
        let mut end = place.at;
        loop {
            let rest = &self.src[end..];
            if rest.starts_with(QUOTES) {
                break;
            }
            let Some(ch) = rest.chars().next() else {
                self.pos = self.src.len();
                return Err(fail(self, "E0104", format!("unterminated text: {QUOTES} is missing")));
            };
            end += ch.len_utf8();
            if ch == '\\' {
                end += self.src[end..].chars().next().map_or(0, char::len_utf8);
            }
        }
        place.open(&self.src[..end]);
        let mut out = String::new();
        while place.at < end {
            let ch = place.step(&self.src[..end]);
            if ch != '\\' {
                out.push(ch);
                continue;
            }
            let escape = place.step(&self.src[..end]);
            out.push(unescape(escape).ok_or_else(|| fail(self, "E0105", format!("unknown escape sequence '\\{escape}'")))?);
        }
        // The line of the closing quotes.
        let last = self.src[..end].rfind('\n').filter(|at| *at >= self.pos && self.src[*at..end].trim().is_empty());
        if last.is_some() {
            out.truncate(out.rfind('\n').unwrap_or(0));
        }
        while self.pos < end + QUOTES.len() {
            self.advance_char();
        }
        Ok(out)
    }
}

/// A position in the source of a text block.
#[derive(Clone, Copy)]
pub(super) struct Place {
    pub at: usize,
    pub line: usize,
    pub col: usize,
    margin: usize,
}

impl Place {
    /// The first character of the string or format string that starts at `span`.
    pub fn first(src: &str, span: Span) -> Self {
        let text = &src[span.start..span.end];
        let quotes = text.find('"').unwrap_or(0);
        let is_block = text[quotes..].len() >= 2 * QUOTES.len() && text[quotes..].starts_with(QUOTES);
        let skip = quotes + if is_block { QUOTES.len() } else { 1 };
        let mut place = Place { at: span.start + skip, line: span.line, col: span.col + skip, margin: 0 };
        if is_block {
            place.open(&src[..span.end - QUOTES.len()]);
        }
        place
    }

    /// Steps over the line break behind the opening quotes. `src` ends where
    /// the text does.
    fn open(&mut self, src: &str) {
        let text = &src[self.at..];
        let Some((first, rest)) = text.split_once('\n') else { return };
        let indent = |line: &str| line.len() - line.trim_start_matches([' ', '\t']).len();
        // The last line counts even if it has nothing but the closing quotes.
        let count = rest.split('\n').count();
        let lines = rest.split('\n').enumerate();
        let counted = lines.filter(|(i, line)| i + 1 == count || !line.trim().is_empty());
        self.margin = counted.map(|(_, line)| indent(line)).min().unwrap_or(0);
        if first.trim().is_empty() {
            self.at += first.len();
            self.step(src);
        }
    }

    /// The character at this place. Goes on to the next one of the text.
    pub fn step(&mut self, src: &str) -> char {
        let mut rest = src[self.at..].chars();
        let mut ch = rest.next().unwrap_or('\0');
        if ch == '\r' && rest.next() == Some('\n') {
            self.at += 1;
            ch = '\n';
        }
        self.at += ch.len_utf8();
        self.col += 1;
        if ch == '\n' {
            self.line += 1;
            let blank = src[self.at..].bytes().take(self.margin).take_while(|b| matches!(b, b' ' | b'\t')).count();
            self.at += blank;
            self.col = 1 + blank;
        }
        ch
    }
}
