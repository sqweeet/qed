//! Names that belong to the compiler. It writes functions, types and variants
//! into the program before the checks, so a program that wrote these names too
//! could reach them without any rule of the language.
use crate::diagnostics::{CompileError, Span};
use crate::syntax::token::{Token, TokenKind};

/// Starts the names of functions, types and variables that the compiler adds,
/// and of the helpers that only the standard library calls.
const OWN: &str = "__qed_";

/// Arithmetic on raw pointers. These two are operations, not names of
/// something the compiler wrote, and programs call them.
const OPERATIONS: [&str; 2] = ["__qed_offset", "__qed_address"];

/// Does the compiler write this name, or give it a meaning of its own? Every
/// other name may begin with `__`.
pub fn is_reserved(name: &str) -> bool {
    let Some(rest) = name.strip_prefix("__") else { return false };
    // `__m0` is a module and `__m0_Circle` a variant of an interface.
    let module = rest.strip_prefix('m').is_some_and(|rest| {
        let after = rest.trim_start_matches(|c: char| c.is_ascii_digit());
        after.len() < rest.len() && (after.is_empty() || after.starts_with('_'))
    });
    let tuple = rest.strip_prefix("Tuple").is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()));
    module || tuple || name.starts_with(OWN) && !OPERATIONS.contains(&name) || name.starts_with("__impl_")
}

/// Is this a variable that the compiler made up?
pub fn is_made_up(name: &str) -> bool {
    // A space cannot be written in a name.
    name.starts_with(OWN) || name.starts_with("__") && name.contains(' ')
}

/// An error for the first reserved name.
pub(super) fn check(file: &str, src: &str, tokens: &[Token]) -> Result<(), CompileError> {
    let found = tokens.iter().find_map(|token| match &token.kind {
        TokenKind::Ident(name) if is_reserved(name) => Some((name, token.span)),
        _ => None,
    });
    found.map_or(Ok(()), |(name, span)| Err(error(file, src, name, span)))
}

fn error(file: &str, src: &str, name: &str, span: Span) -> CompileError {
    let hint = match name.strip_prefix("__impl_").and_then(|rest| rest.split_once("__")) {
        Some((object, method)) if !object.is_empty() && !method.is_empty() => {
            format!("write the method inside of `impl {object}` and call it as `value.{method}(...)`")
        }
        _ => "choose another name; `__` followed by `qed_`, `impl_`, `m` or `Tuple` with a number is taken".to_string(),
    };
    CompileError::with_span("E0234", file, src, span, format!("the name '{name}' belongs to the compiler")).with_hint(hint)
}
