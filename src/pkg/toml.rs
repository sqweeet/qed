use std::collections::HashMap;
use std::path::Path;

use crate::diagnostics::CompileError;

#[derive(Debug, Clone)]
pub enum TomlValue {
    Str(String),
    Bool(bool),
    Int(i64),
    Array(Vec<TomlValue>),
    Table(HashMap<String, TomlValue>),
}

impl TomlValue {
    pub fn as_str(&self) -> Option<&str> {
        match self {
            TomlValue::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            TomlValue::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_str_array(&self) -> Option<Vec<String>> {
        match self {
            TomlValue::Array(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(item.as_str()?.to_string());
                }
                Some(out)
            }
            _ => None,
        }
    }

    pub fn as_table(&self) -> Option<&HashMap<String, TomlValue>> {
        match self {
            TomlValue::Table(t) => Some(t),
            _ => None,
        }
    }
}

pub type TomlDoc = HashMap<String, HashMap<String, TomlValue>>;

/// Minimal, zero-dependency TOML parser supporting sections (`[sec]`),
/// strings, booleans, integers, string arrays (single & multi-line), and inline tables (`{ k = v }`).
pub fn parse_toml(path: &Path, input: &str) -> Result<TomlDoc, CompileError> {
    let file = path.display().to_string();
    let mut doc: TomlDoc = HashMap::new();
    let mut section = String::new();

    let lines: Vec<&str> = input.lines().collect();
    let mut idx = 0usize;

    while idx < lines.len() {
        let line_no = idx + 1;
        let raw = strip_comment(lines[idx]).trim();
        idx += 1;
        if raw.is_empty() {
            continue;
        }

        if raw.starts_with('[') && raw.ends_with(']') {
            section = raw[1..raw.len() - 1].trim().to_string();
            doc.entry(section.clone()).or_default();
            continue;
        }

        let Some(eq_pos) = raw.find('=') else {
            return Err(CompileError::new(
                "E0260",
                &file,
                format!("line {}: expected 'key = value' in qed.toml", line_no),
            ));
        };
        let key = raw[..eq_pos].trim().to_string();
        let mut val_buf = raw[eq_pos + 1..].trim().to_string();

        // Support multi-line arrays `[ ... \n ... ]`
        if val_buf.starts_with('[') && !brackets_balanced(&val_buf) {
            while idx < lines.len() && !brackets_balanced(&val_buf) {
                val_buf.push(' ');
                val_buf.push_str(strip_comment(lines[idx]).trim());
                idx += 1;
            }
        }

        let val = parse_value(&val_buf, &file, line_no, 0)?;
        doc.entry(section.clone()).or_default().insert(key, val);
    }

    Ok(doc)
}

fn parse_value(s: &str, file: &str, line: usize, depth: usize) -> Result<TomlValue, CompileError> {
    // The CLI reads the manifest before starting a compilation worker.
    // Keep malformed nested tables/arrays off the host thread's stack.
    if depth > 64 {
        return Err(CompileError::new(
            "E0260", file, format!("line {line}: value nesting exceeds 64 levels in qed.toml"),
        ));
    }
    let s = s.trim();
    if s.starts_with('"') {
        return parse_quoted_str(s, file, line).map(TomlValue::Str);
    }
    if s == "true" {
        return Ok(TomlValue::Bool(true));
    }
    if s == "false" {
        return Ok(TomlValue::Bool(false));
    }
    if s.starts_with('[') && s.ends_with(']') {
        let inner = s[1..s.len() - 1].trim();
        if inner.is_empty() {
            return Ok(TomlValue::Array(Vec::new()));
        }
        let mut items = Vec::new();
        for part in split_top_level(inner, ',') {
            let trimmed = part.trim();
            if !trimmed.is_empty() {
                items.push(parse_value(trimmed, file, line, depth + 1)?);
            }
        }
        return Ok(TomlValue::Array(items));
    }
    if s.starts_with('{') && s.ends_with('}') {
        let inner = s[1..s.len() - 1].trim();
        let mut map = HashMap::new();
        if !inner.is_empty() {
            for part in split_top_level(inner, ',') {
                let p = part.trim();
                if p.is_empty() {
                    continue;
                }
                let Some(eq) = p.find('=') else {
                    return Err(CompileError::new(
                        "E0260",
                        file,
                        format!("line {}: expected 'k = v' inside inline table", line),
                    ));
                };
                let k = p[..eq].trim().to_string();
                let v = parse_value(p[eq + 1..].trim(), file, line, depth + 1)?;
                map.insert(k, v);
            }
        }
        return Ok(TomlValue::Table(map));
    }
    if let Ok(n) = s.parse::<i64>() {
        return Ok(TomlValue::Int(n));
    }
    Err(CompileError::new(
        "E0260",
        file,
        format!("line {}: unsupported TOML value '{}'", line, s),
    ))
}

fn parse_quoted_str(s: &str, file: &str, line: usize) -> Result<String, CompileError> {
    if !s.starts_with('"') || !s.ends_with('"') || s.len() < 2 {
        return Err(CompileError::new(
            "E0260",
            file,
            format!("line {}: unterminated string in qed.toml", line),
        ));
    }
    let mut out = String::new();
    let mut chars = s[1..s.len() - 1].chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => {
                    return Err(CompileError::new(
                        "E0260",
                        file,
                        format!("line {}: trailing backslash in string", line),
                    ));
                }
            }
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

fn strip_comment(line: &str) -> &str {
    let mut in_str = false;
    let mut escaped = false;
    for (i, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_str {
            escaped = true;
            continue;
        }
        if ch == '"' {
            in_str = !in_str;
        } else if ch == '#' && !in_str {
            return &line[..i];
        }
    }
    line
}

fn brackets_balanced(s: &str) -> bool {
    let mut depth = 0i32;
    let mut in_str = false;
    let mut escaped = false;
    for ch in s.chars() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_str {
            escaped = true;
            continue;
        }
        if ch == '"' {
            in_str = !in_str;
        } else if !in_str {
            if ch == '[' {
                depth += 1;
            } else if ch == ']' {
                depth -= 1;
            }
        }
    }
    depth <= 0
}

fn split_top_level(s: &str, sep: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut in_str = false;
    let mut escaped = false;
    let mut depth = 0i32;
    let mut start = 0usize;

    for (i, ch) in s.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_str {
            escaped = true;
            continue;
        }
        if ch == '"' {
            in_str = !in_str;
        } else if !in_str {
            match ch {
                '[' | '{' => depth += 1,
                ']' | '}' => depth -= 1,
                c if c == sep && depth == 0 => {
                    parts.push(&s[start..i]);
                    start = i + c.len_utf8();
                }
                _ => {}
            }
        }
    }
    parts.push(&s[start..]);
    parts
}
