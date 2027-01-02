//! What an object file depends on besides its own source.
use std::collections::BTreeSet;
use std::path::{Component, Path, PathBuf};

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

/// What the directives of a text ask for.
#[derive(Debug, Default, PartialEq)]
pub(super) struct Includes {
    /// Files that must stay absent: a new header next to the text would be
    /// found before the one the compiler used.
    pub missing: Vec<PathBuf>,
    /// Those that are there, next to the text.
    pub near: Vec<PathBuf>,
    /// Names for the search path.
    pub names: Vec<String>,
    /// `#pragma once` or `#import`: is a file one that was read before?
    pub asks_once: bool,
}

/// None if the text depends on something that cannot be followed. An installed
/// header may ask for the next one of its name: that one is installed as well.
pub(super) fn includes(file: &Path, text: &str, is_installed: bool) -> Option<Includes> {
    let dir = file.parent().unwrap_or(Path::new("."));
    let text = scan::plain(text);
    if UNTRACKED.iter().any(|word| text.contains(word)) {
        return None;
    }
    let mut found = Includes { asks_once: text.contains("once"), ..Includes::default() };
    for directive in text.lines().filter_map(|line| line.trim_start().strip_prefix('#')).map(str::trim_start) {
        if directive.starts_with("embed") {
            return None;
        }
        if let Some(name) = directive.strip_prefix("include_next").map(str::trim_start) {
            let name = name.strip_prefix(['<', '"']).filter(|_| is_installed)?;
            found.names.push(name.split(['>', '"']).next()?.to_string());
            continue;
        }
        found.asks_once |= directive.starts_with("import");
        let name = directive.strip_prefix("include").or(directive.strip_prefix("import"));
        let Some(name) = name.map(str::trim_start) else { continue };
        if let Some(name) = name.strip_prefix('"') {
            let name = name.split('"').next()?;
            let candidate = dir.join(name);
            if candidate.exists() {
                found.near.push(candidate);
            } else {
                found.missing.push(candidate);
                found.names.push(name.to_string());
            }
        } else {
            found.names.push(name.strip_prefix('<')?.split('>').next()?.to_string());
        }
    }
    Some(found)
}

/// The folders where the compiler looks for headers, as `-v` lists them. None
/// if it prints no such list.
pub(super) fn search_path(report: &str) -> Option<Vec<PathBuf>> {
    let (_, list) = report.split_once("#include <...> search starts here:")?;
    let (list, _) = list.split_once("End of search list.")?;
    let quoted = report.split_once("#include \"...\" search starts here:").map_or("", |(_, rest)| rest);
    let quoted = quoted.lines().skip(1).take_while(|line| line.starts_with(' '));
    let dirs = quoted.chain(list.lines()).map(str::trim).filter(|dir| !dir.is_empty());
    Some(dirs.filter(|dir| !dir.ends_with("(framework directory)")).map(PathBuf::from).collect())
}

/// Every file that one of the names can mean.
pub(super) fn candidates(names: &BTreeSet<String>, search: &[PathBuf]) -> Vec<PathBuf> {
    search.iter().flat_map(|dir| names.iter().map(move |name| dir.join(name))).filter(|path| path.is_file()).collect()
}

/// Where compilers, systems and package managers keep headers. They replace
/// them as files, so `inputs::stamp` identifies one. Projects live elsewhere.
const SYSTEM: &[&str] = &[
    "/usr/include", "/usr/lib", "/usr/local/include", "/usr/local/Cellar", "/usr/local/opt", "/Library/Developer",
    "/opt/homebrew", "/opt/local", "/nix/store", "/snap",
];
/// Folders where single packages come and go. A header there may look for one
/// that is installed later.
const PACKAGES: &[&str] = &[
    "/usr/include", "/usr/local/include", "/usr/local/Cellar", "/usr/local/opt", "/opt/homebrew", "/opt/local",
];

/// On Windows the headers come with the compiler, which can be anywhere:
/// `C:/msys64/ucrt64` for `C:/msys64/ucrt64/bin/gcc.exe`. A compiler right
/// under the root of a drive tells nothing.
pub(super) fn windows_toolchain(compiler: &Path) -> Option<String> {
    let text = plain_path(&real(compiler));
    let (dir, _) = text.rsplit_once('/')?;
    let (root, _) = dir.rsplit_once('/')?;
    root.contains('/').then(|| format!("{root}/"))
}

/// Windows ignores case and accepts both separators.
fn plain_path(path: &Path) -> String {
    let text = path.to_string_lossy().replace('\\', "/").to_lowercase();
    text.strip_prefix("//?/").map(str::to_string).unwrap_or(text)
}

/// Where the file is, whatever links and `..` lead there.
pub(super) fn real(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| {
        let mut plain = PathBuf::new();
        for part in path.components() {
            if part != Component::ParentDir || !plain.pop() {
                plain.push(part);
            }
        }
        plain
    })
}

pub(super) fn is_system(path: &Path, toolchain: Option<&str>) -> bool {
    let path = &real(path);
    // Several versions of Xcode stand side by side as `Xcode_16.4.app`.
    let xcode = path.strip_prefix("/Applications").ok().and_then(|rest| rest.iter().next()?.to_str());
    SYSTEM.iter().any(|dir| path.starts_with(dir))
        || xcode.is_some_and(|app| app.starts_with("Xcode") && app.ends_with(".app"))
        || toolchain.is_some_and(|dir| plain_path(path).starts_with(dir))
}

/// Can what an installed header finds change without a change of its own? The
/// headers of a compiler come with it as a whole. On Windows they share a
/// folder with the packages.
pub(super) fn is_from_package(path: &Path, toolchain: Option<&str>) -> bool {
    let path = &real(path);
    let text = plain_path(path);
    let is_builtin = ["/lib/gcc/", "/lib/clang/"].iter().any(|dir| text.contains(dir));
    !is_builtin && (toolchain.is_some_and(|dir| text.starts_with(dir)) || PACKAGES.iter().any(|dir| path.starts_with(dir)))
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
        for path in ["/opt/work/app/config.h", "/usr/local/src/app/config.h", "/usr/src/app/config.h", "/Applications/My.app/a.h", "src/config.h",
            "/usr/lib/../../work/config.h"] {
            assert!(!is_system(Path::new(path), None), "{path}");
        }
        let toolchain = windows_toolchain(Path::new(r"D:\a\_temp\msys64\ucrt64\bin\gcc.exe"));
        assert_eq!(toolchain.as_deref(), Some("d:/a/_temp/msys64/ucrt64/"));
        assert!(is_system(Path::new("D:/a/_temp/msys64/ucrt64/bin/../lib/gcc/include/stddef.h"), toolchain.as_deref()));
        assert!(!is_system(Path::new(r"D:\a\_temp\msys64\ucrt64-app\config.h"), toolchain.as_deref()));
        assert_eq!(windows_toolchain(Path::new(r"C:\bin\gcc.exe")), None);
    }

    #[test]
    fn headers_of_packages_are_told_from_those_of_the_compiler() {
        for path in ["/usr/include/curl/curl.h", "/usr/local/include/a.h", "/opt/homebrew/include/a.h"] {
            assert!(is_from_package(Path::new(path), None), "{path}");
        }
        for path in ["/usr/lib/gcc/x86_64-linux-gnu/14/include/stddef.h", "/Library/Developer/a.h", "/nix/store/x/include/a.h",
            "/opt/homebrew/Cellar/llvm/20/lib/clang/20/include/stdint.h"] {
            assert!(!is_from_package(Path::new(path), None), "{path}");
        }
        let toolchain = Some("c:/msys64/ucrt64/");
        assert!(is_from_package(Path::new(r"C:\msys64\ucrt64\include\zlib.h"), toolchain));
        assert!(!is_from_package(Path::new(r"C:\msys64\ucrt64\lib\gcc\include\stddef.h"), toolchain));
    }

    #[test]
    fn the_search_path_is_read_from_the_report_of_the_compiler() {
        let report = "ignoring nonexistent directory \"/x\"\n#include \"...\" search starts here:\n q\n#include <...> search starts here:\n \
                      /usr/lib/gcc/include\n /my dir\n /F (framework directory)\nEnd of search list.\nrest\n";
        assert_eq!(search_path(report), Some(["q", "/usr/lib/gcc/include", "/my dir"].map(PathBuf::from).to_vec()));
        assert_eq!(search_path(&report.replace('\n', "\r\n")), search_path(report));
        assert_eq!(search_path("gcc version 13"), None);
    }

    #[test]
    fn text_that_cannot_be_followed_is_refused() {
        let includes = |text| includes(Path::new("none/a.c"), text, false).map(|found| found.missing);
        assert_eq!(includes("#include <stdio.h>\n# include \"b.h\"\nint x;"), Some(vec![PathBuf::from("none/b.h")]));
        for text in ["/* c */ #include \"b.h\"", "%:include \"b.h\"", "#/**/include \"b.h\"", "#inc\\\nlude \"b.h\""] {
            assert_eq!(includes(text), Some(vec![PathBuf::from("none/b.h")]), "{text}");
        }
        for text in ["#include NAME", "const char *t = __TIME__;", "__asm__(\".incbin \\\"a\\\"\");",
            "__asm__(\".inc\" \"bin \\\"a\\\"\");", "char *t = __TI\\\nME__;"] {
            assert_eq!(includes(text), None, "{text}");
        }
        let next = "#include_next <limits.h>";
        assert_eq!(includes(next), None);
        assert_eq!(super::includes(Path::new("/usr/include/limits.h"), next, true), Some(Includes { names: vec!["limits.h".to_string()], ..Includes::default() }));
    }
}
