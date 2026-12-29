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

/// Text whose object depends on more than the files that `-MD` lists: a test
/// for a header, data pulled in by the assembler, the time of the build.
const UNTRACKED: &[&str] =
    &["__has_include", "__has_embed", ".incbin", ".include", "__DATE__", "__TIME__", "__TIMESTAMP__"];

/// Files that must stay absent: a new header next to `file` would be found
/// before the one the compiler used. None if the text depends on something
/// that cannot be followed.
pub(super) fn quoted_includes(file: &Path, text: &str) -> Option<Vec<PathBuf>> {
    let dir = file.parent().unwrap_or(Path::new("."));
    if UNTRACKED.iter().any(|word| text.contains(word)) {
        return None;
    }
    let mut missing = Vec::new();
    for line in text.lines() {
        let Some(rest) = line.trim_start().strip_prefix('#') else {
            // A directive may follow a comment on the same line.
            if line.contains('#') && line.contains("include") {
                return None;
            }
            continue;
        };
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

/// Where compilers, systems and package managers keep headers. They replace
/// them as files, so size and time identify one. Projects live elsewhere.
const SYSTEM: &[&str] = &[
    "/usr/include", "/usr/lib", "/usr/local/include", "/Library/Developer", "/Applications/Xcode.app",
    "/opt/homebrew", "/opt/local", "/nix/store", "/snap",
];

pub(super) fn is_system(path: &Path) -> bool {
    SYSTEM.iter().any(|dir| path.starts_with(dir))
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_installed_headers_count_as_system() {
        for path in ["/usr/include/stdio.h", "/usr/lib/gcc/x86_64-linux-gnu/14/include/stddef.h", "/opt/homebrew/include/z.h"] {
            assert!(is_system(Path::new(path)), "{path}");
        }
        for path in ["/opt/work/app/config.h", "/usr/local/src/app/config.h", "/usr/src/app/config.h", "src/config.h"] {
            assert!(!is_system(Path::new(path)), "{path}");
        }
    }

    #[test]
    fn text_that_cannot_be_followed_is_refused() {
        let includes = |text| quoted_includes(Path::new("none/a.c"), text);
        assert_eq!(includes("#include <stdio.h>\n# include \"b.h\"\nint x;"), Some(vec![PathBuf::from("none/b.h")]));
        for text in ["#include NAME", "/* c */ #include \"b.h\"", "const char *t = __TIME__;", "__asm__(\".incbin \\\"a\\\"\");"] {
            assert_eq!(includes(text), None, "{text}");
        }
    }
}
