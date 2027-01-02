//! C text as the preprocessor sees it, as far as directives and strings go.

/// Joins spliced lines, replaces comments by a blank, writes `%:` as `#` and
/// merges neighbouring string literals. What follows a `#` at the start of a
/// line of the result is a directive, and no other text is one.
pub(super) fn plain(text: &str) -> String {
    let text = joined(text.strip_prefix('\u{feff}').unwrap_or(text));
    let mut scan = Scan { rest: &text, out: String::with_capacity(text.len()), line: 0, string: None };
    while !scan.rest.is_empty() {
        scan.step();
    }
    scan.out
}

/// A backslash joins two lines, also if blanks follow it.
fn joined(text: &str) -> String {
    let text = text.replace("\r\n", "\n").replace('\r', "\n");
    let mut out = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        match line.trim_end().strip_suffix('\\') {
            Some(start) if line.ends_with('\n') => out.push_str(start),
            _ => out.push_str(line),
        }
    }
    out
}

struct Scan<'a> {
    rest: &'a str,
    out: String,
    /// Where the last line of `out` starts.
    line: usize,
    /// The closing quote of a string if only blanks came after it.
    string: Option<usize>,
}

impl Scan<'_> {
    fn take(&mut self, len: usize) {
        self.out.push_str(&self.rest[..len]);
        self.rest = &self.rest[len..];
    }

    fn step(&mut self) {
        let rest = self.rest;
        let first = rest.chars().next().expect("the caller has asked");
        match first {
            '\n' => {
                if self.is_directive() {
                    self.string = None;
                }
                self.take(1);
                self.line = self.out.len();
            }
            '/' if rest.starts_with("/*") => {
                self.rest = rest[2..].split_once("*/").map_or("", |(_, rest)| rest);
                self.out.push(' ');
            }
            '/' if rest.starts_with("//") => self.rest = &rest[rest.find('\n').unwrap_or(rest.len())..],
            '%' if rest.starts_with("%:") && self.out[self.line..].trim().is_empty() => {
                self.out.push('#');
                self.rest = &rest[2..];
            }
            '"' if self.raw_string() => {}
            // C++ writes 1'000'000.
            '\'' if self.word().starts_with(|c: char| c.is_ascii_digit()) => self.take(1),
            '"' | '\'' => self.quoted(first),
            // `//` and `/*` in the name of a header are no comments.
            '<' if self.names_file() => self.take(rest.find(['>', '\n']).unwrap_or(rest.len())),
            _ => {
                if !first.is_whitespace() {
                    self.string = None;
                }
                self.take(first.len_utf8());
            }
        }
    }

    fn quoted(&mut self, quote: char) {
        let mut chars = self.rest.char_indices().skip(1);
        let mut end = self.rest.len();
        while let Some((i, c)) = chars.next() {
            match c {
                '\\' => drop(chars.next()),
                // The preprocessor lets a lone quote end with its line.
                '\n' => {
                    end = i;
                    break;
                }
                c if c == quote => {
                    end = i + 1;
                    break;
                }
                _ => {}
            }
        }
        let is_string = quote == '"' && !self.names_file();
        if let Some(last) = self.string.take().filter(|_| is_string) {
            self.out.truncate(last);
            self.rest = &self.rest[1..];
            end -= 1;
        }
        self.take(end);
        self.string = (is_string && self.out.ends_with('"')).then(|| self.out.len() - 1);
        // Merging may have removed the end of a line.
        self.line = self.out.rfind('\n').map_or(0, |i| i + 1);
    }

    /// `R"x(...)x"`: quotes, backslashes and comment marks mean nothing inside.
    fn raw_string(&mut self) -> bool {
        if !matches!(self.word(), "R" | "LR" | "uR" | "UR" | "u8R") {
            return false;
        }
        let Some((mark, text)) = self.rest[1..].split_once('(') else { return false };
        if mark.len() > 16 || mark.contains([' ', ')', '\\', '\n', '"']) {
            return false;
        }
        let Some((text, rest)) = text.split_once(&format!("){mark}\"")) else { return false };
        self.out.push('"');
        self.out.push_str(&text.replace('\n', " "));
        self.out.push('"');
        self.rest = rest;
        self.string = None;
        true
    }

    /// The name or number that `out` ends with.
    fn word(&self) -> &str {
        let start = self.out.rfind(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '\'' | '.')));
        &self.out[start.map_or(0, |i| i + self.out[i..].chars().next().map_or(1, char::len_utf8))..]
    }

    fn is_directive(&self) -> bool {
        self.out[self.line..].trim_start().starts_with('#')
    }

    fn names_file(&self) -> bool {
        let line = self.out[self.line..].trim_start().strip_prefix('#').map(str::trim);
        line.is_some_and(|word| matches!(word, "include" | "import" | "include_next" | "embed"))
    }
}

#[cfg(test)]
mod tests {
    use super::plain;

    #[test]
    fn directives_stand_at_the_start_of_a_line() {
        for (text, wanted) in [
            ("#inc\\\nlude \"a.h\"", "#include \"a.h\""),
            ("#inc\\ \t\r\nlude \"a.h\"", "#include \"a.h\""),
            ("%:include \"a.h\"", "#include \"a.h\""),
            ("/*\n*/#/**/include/* \n */\"a.h\" // x", " # include \"a.h\" "),
            ("#include <a//b.h>\n#include <a/*b.h>\nint x;", "#include <a//b.h>\n#include <a/*b.h>\nint x;"),
            ("// a \\\n b\n#include \"a.h\"", "\n#include \"a.h\""),
            ("#error don't /* x\n#include \"a.h\"", "#error don't /* x\n#include \"a.h\""),
            ("char c = '\"'; /* \" */ char *s = \"/*\";", "char c = '\"';   char *s = \"/*\";"),
            ("x = 1'000; /* ' */ y", "x = 1'000;   y"),
            ("R\"x(\"/*)x\" /**/ y", "R\"\"/*\"   y"),
            ("\u{feff}#include \"a.h\"", "#include \"a.h\""),
        ] {
            assert_eq!(plain(text), wanted, "{text:?}");
        }
    }

    #[test]
    fn neighbouring_strings_are_one() {
        assert_eq!(plain("asm(\".inc\" \"bin\" /**/\n\" x\")"), "asm(\".incbin x\")");
        assert_eq!(plain("f(\"a\", \"b\")"), "f(\"a\", \"b\")");
        assert_eq!(plain("#include \"a.h\"\n\"b\""), "#include \"a.h\"\n\"b\"");
        assert_eq!(plain("#define A \"a\"\n\"b\""), "#define A \"a\"\n\"b\"");
    }
}
