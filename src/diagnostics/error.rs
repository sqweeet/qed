use std::fmt;

use super::Span;

#[derive(Debug, Clone)]
pub struct CompileError {
    pub code: &'static str,
    pub file: String,
    pub message: String,
    pub hint: Option<String>,
    pub counterexample: Option<Vec<(String, i128)>>,
    pub span: Option<Span>,
    pub source_line: Option<String>,
    /// Independent errors that were found in the same run.
    pub more: Vec<CompileError>,
}

impl CompileError {
    pub fn new(code: &'static str, file: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code,
            file: file.into(),
            message: message.into(),
            hint: None,
            counterexample: None,
            span: None,
            source_line: None,
            more: Vec::new(),
        }
    }

    pub fn with_span(
        code: &'static str,
        file: impl Into<String>,
        source: &str,
        span: Span,
        message: impl Into<String>,
    ) -> Self {
        let source_line = source
            .lines()
            .nth(span.line.saturating_sub(1))
            .map(|s| s.to_string());
        Self {
            code,
            file: file.into(),
            message: message.into(),
            hint: None,
            counterexample: None,
            span: Some(span),
            source_line,
            more: Vec::new(),
        }
    }

    /// One error that carries all the others.
    pub fn all(errors: Vec<CompileError>) -> Option<Self> {
        let mut errors = errors.into_iter();
        let first = errors.next()?;
        Some(Self { more: errors.collect(), ..first })
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    pub fn with_counterexample(mut self, ce: Vec<(String, i128)>) -> Self {
        if !ce.is_empty() {
            self.counterexample = Some(ce);
        }
        self
    }

    pub fn to_json_item(&self) -> String {
        let line = self.span.map(|s| s.line).unwrap_or(0);
        let col = self.span.map(|s| s.col).unwrap_or(0);
        let hint_json = match &self.hint {
            Some(h) => format!("\"{}\"", escape_json(h)),
            None => "null".to_string(),
        };
        let ce_json = match &self.counterexample {
            Some(entries) => {
                let pairs: Vec<String> = entries
                    .iter()
                    .map(|(k, v)| format!("\"{}\":{}", escape_json(k), v))
                    .collect();
                format!("{{{}}}", pairs.join(","))
            }
            None => "null".to_string(),
        };
        format!(
            "{{\"code\":\"{}\",\"file\":\"{}\",\"line\":{},\"col\":{},\"message\":\"{}\",\"hint\":{},\"counterexample\":{}}}",
            escape_json(self.code),
            escape_json(&self.file),
            line,
            col,
            escape_json(&self.message),
            hint_json,
            ce_json
        )
    }

    pub fn to_json(&self) -> String {
        let items: Vec<String> = std::iter::once(self).chain(&self.more).map(Self::to_json_item).collect();
        format!("{{\"ok\":false,\"errors\":[{}]}}", items.join(","))
    }
}

pub fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(span) = self.span {
            writeln!(
                f,
                "error[{}]: {} ({}:{}:{})",
                self.code, self.message, self.file, span.line, span.col
            )?;
            if let Some(line_str) = &self.source_line {
                let line_num = span.line.to_string();
                let pad = " ".repeat(line_num.len());
                writeln!(f, "{} |", pad)?;
                writeln!(f, "{} | {}", line_num, line_str)?;
                // Columns count Unicode scalar values, but span lengths count
                // UTF-8 bytes. Keep tabs so the marker follows source indentation.
                let mut chars = line_str.chars();
                let prefix: String = chars.by_ref().take(span.col.saturating_sub(1))
                    .map(|c| if c == '\t' { '\t' } else { ' ' })
                    .collect();
                let bytes = span.end.saturating_sub(span.start);
                let width = chars.as_str().char_indices().take_while(|&(i, _)| i < bytes).count();
                writeln!(f, "{} | {}{}", pad, prefix, "^".repeat(width.max(1)))?;
            }
        } else {
            writeln!(f, "error[{}]: {} ({})", self.code, self.message, self.file)?;
        }
        if let Some(ce) = &self.counterexample {
            let parts: Vec<String> = ce.iter().map(|(k, v)| format!("{} = {}", k, v)).collect();
            writeln!(f, "counterexample: {}", parts.join(", "))?;
        }
        if let Some(hint) = &self.hint {
            writeln!(f, "hint: {}", hint)?;
        }
        for error in &self.more {
            write!(f, "\n{error}")?;
        }
        Ok(())
    }
}

impl std::error::Error for CompileError {}
