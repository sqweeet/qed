//! What an object file depends on besides its own source.
use std::path::{Path, PathBuf};

use super::scan;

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

/// Does the C text read no other file? A name from the program cannot start a
/// line with `#`.
pub(super) fn stands_alone(text: &str) -> bool {
    text.lines().filter_map(|line| line.trim_start().strip_prefix('#')).all(|directive| {
        let name = directive.trim_start();
        !["include", "embed", "import"].iter().any(|word| name.starts_with(word)) && !name.contains("__has_")
    })
}

/// Files that must stay absent: a new header next to `file` would be found
/// before the one the compiler used. None if the text depends on something
/// that cannot be followed.
pub(super) fn quoted_includes(file: &Path, text: &str) -> Option<Vec<PathBuf>> {
    let dir = file.parent().unwrap_or(Path::new("."));
    let text = scan::plain(text);
    if UNTRACKED.iter().any(|word| text.contains(word)) {
        return None;
    }
    let mut missing = Vec::new();
    for directive in text.lines().filter_map(|line| line.trim_start().strip_prefix('#')).map(str::trim_start) {
        let name = match directive.strip_prefix("include_next").or(directive.strip_prefix("embed")) {
            Some(_) => return None,
            None => directive.strip_prefix("include").or(directive.strip_prefix("import")),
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
/// them as files, so `inputs::stamp` identifies one. Projects live elsewhere.
const SYSTEM: &[&str] = &[
    "/usr/include", "/usr/lib", "/usr/local/include", "/Library/Developer",
    "/opt/homebrew", "/opt/local", "/nix/store", "/snap",
];

/// On Windows the headers come with the compiler, which can be anywhere:
/// `C:/msys64/ucrt64` for `C:/msys64/ucrt64/bin/gcc.exe`. A compiler right
/// under the root of a drive tells nothing.
pub(super) fn windows_toolchain(compiler: &Path) -> Option<String> {
    let text = plain_path(compiler);
    let (dir, _) = text.rsplit_once('/')?;
    let (root, _) = dir.rsplit_once('/')?;
    root.contains('/').then(|| format!("{root}/"))
}

/// Windows ignores case and accepts both separators.
fn plain_path(path: &Path) -> String {
    path.to_string_lossy().replace('\\', "/").to_lowercase()
}

pub(super) fn is_system(path: &Path, toolchain: Option<&str>) -> bool {
    // Several versions of Xcode stand side by side as `Xcode_16.4.app`.
    let xcode = path.strip_prefix("/Applications").ok().and_then(|rest| rest.iter().next()?.to_str());
    SYSTEM.iter().any(|dir| path.starts_with(dir))
        || xcode.is_some_and(|app| app.starts_with("Xcode") && app.ends_with(".app"))
        || toolchain.is_some_and(|dir| plain_path(path).starts_with(dir))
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
    fn text_that_reads_a_file_does_not_stand_alone() {
        assert!(stands_alone("#define A 1\n#ifdef A\nchar *s = \"#include\";\n#line 3 \"a.qed\"\n"));
        for text in ["#include <setjmp.h>", "int x;\n  # include \"a.h\"", "#include_next <a.h>", "#if __has_include(<a.h>)"] {
            assert!(!stands_alone(text), "{text}");
        }
    }

    #[test]
    fn only_installed_headers_count_as_system() {
        for path in ["/usr/include/stdio.h", "/usr/lib/gcc/x86_64-linux-gnu/14/include/stddef.h", "/opt/homebrew/include/z.h",
            "/Applications/Xcode.app/a.h", "/Applications/Xcode_16.4.app/Contents/Developer/a.h"] {
            assert!(is_system(Path::new(path), None), "{path}");
        }
        for path in ["/opt/work/app/config.h", "/usr/local/src/app/config.h", "/usr/src/app/config.h", "/Applications/My.app/a.h", "src/config.h"] {
            assert!(!is_system(Path::new(path), None), "{path}");
        }
        let toolchain = windows_toolchain(Path::new(r"D:\a\_temp\msys64\ucrt64\bin\gcc.exe"));
        assert_eq!(toolchain.as_deref(), Some("d:/a/_temp/msys64/ucrt64/"));
        assert!(is_system(Path::new("D:/a/_temp/msys64/ucrt64/bin/../lib/gcc/include/stddef.h"), toolchain.as_deref()));
        assert!(!is_system(Path::new(r"D:\a\_temp\msys64\ucrt64-app\config.h"), toolchain.as_deref()));
        assert_eq!(windows_toolchain(Path::new(r"C:\bin\gcc.exe")), None);
    }

    #[test]
    fn text_that_cannot_be_followed_is_refused() {
        let includes = |text| quoted_includes(Path::new("none/a.c"), text);
        assert_eq!(includes("#include <stdio.h>\n# include \"b.h\"\nint x;"), Some(vec![PathBuf::from("none/b.h")]));
        for text in ["/* c */ #include \"b.h\"", "%:include \"b.h\"", "#/**/include \"b.h\"", "#inc\\\nlude \"b.h\""] {
            assert_eq!(includes(text), Some(vec![PathBuf::from("none/b.h")]), "{text}");
        }
        for text in ["#include NAME", "const char *t = __TIME__;", "__asm__(\".incbin \\\"a\\\"\");",
            "__asm__(\".inc\" \"bin \\\"a\\\"\");", "char *t = __TI\\\nME__;"] {
            assert_eq!(includes(text), None, "{text}");
        }
    }
}
