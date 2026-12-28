//! What an object file depends on besides its own source.
use std::path::{Path, PathBuf};

/// Reads the make rule that `-MD` writes: `out: a.c b.h \`.
pub(super) fn parse_rule(rule: &str) -> Option<Vec<PathBuf>> {
    // The target may hold a drive letter: its colon has no blank after it.
    let start = [": ", ":\n", ":\r"].iter().filter_map(|end| rule.find(end)).min()?;
    let mut paths = Vec::new();
    let mut word = String::new();
    let mut chars = rule[start + 1..].chars().peekable();
    while let Some(c) = chars.next() {
        match (c, chars.peek()) {
            ('\\', Some('\r' | '\n')) => {}
            ('\\', Some(&next @ (' ' | '#'))) => {
                chars.next();
                word.push(next);
            }
            ('$', Some('$')) => {
                chars.next();
                word.push('$');
            }
            (' ' | '\n' | '\r' | '\t', _) => {
                if !word.is_empty() {
                    paths.push(PathBuf::from(std::mem::take(&mut word)));
                }
            }
            _ => word.push(c),
        }
    }
    if !word.is_empty() {
        paths.push(PathBuf::from(word));
    }
    (!paths.is_empty()).then_some(paths)
}

/// Files that must stay absent: a new header next to `file` would be found
/// before the one the compiler used. None if the text includes files in a way
/// that cannot be followed.
pub(super) fn quoted_includes(file: &Path, text: &str) -> Option<Vec<PathBuf>> {
    let dir = file.parent().unwrap_or(Path::new("."));
    if text.contains("__has_include") || text.contains("__has_embed") {
        return None;
    }
    let mut missing = Vec::new();
    for line in text.lines() {
        let Some(rest) = line.trim_start().strip_prefix('#') else { continue };
        let rest = rest.trim_start();
        let name = match rest.strip_prefix("include_next").or(rest.strip_prefix("embed")) {
            Some(_) => return None,
            None => rest.strip_prefix("include").or(rest.strip_prefix("import")),
        };
        let Some(name) = name.map(str::trim_start) else { continue };
        if let Some(name) = name.strip_prefix('"') {
            let candidate = dir.join(name.split('"').next()?);
            if !candidate.exists() {
                missing.push(candidate);
            }
        } else if !name.starts_with('<') {
            return None;
        }
    }
    Some(missing)
}

/// A header that belongs to the compiler or the system. Package managers
/// replace those as files, so size and time identify them.
pub(super) fn is_system(path: &Path) -> bool {
    ["/usr", "/Library/Developer", "/Applications", "/opt", "/nix", "/snap"].iter().any(|dir| path.starts_with(dir))
}

/// /usr/local/include comes before the system headers in the search path.
pub(super) fn local_override(path: &Path) -> Option<PathBuf> {
    let text = path.to_str()?;
    if text.starts_with("/usr/local/") {
        return None;
    }
    let (_, name) = text.rsplit_once("/include/")?;
    let candidate = Path::new("/usr/local/include").join(name);
    (!candidate.exists()).then_some(candidate)
}
