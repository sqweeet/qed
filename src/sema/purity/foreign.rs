//! The C functions a contract may call. Any other may do everything.
//!
//! A name says what a function does only if `std` declares it. What a program
//! declares itself may be anything, so its own declarations count for nothing
//! but the functions of `libm` that take and return only numbers. A program
//! that links its own C code under the name of a function of `libm` or one that
//! `std` declares is trusted not to change what QED sees.
use crate::sema::ir::TFuncRef;
use crate::syntax::ast::Type;

pub(super) enum Foreign {
    /// Only reads, and returns a number.
    Reads,
    /// Only reads, and returns a place inside its first argument.
    Finds,
    /// Writes into one argument and returns a number.
    Fills(usize),
    /// Only reads if its second argument is `null`, else it writes there where
    /// in the first one it stopped.
    Ends,
    /// Fills its first argument and returns it. True if it copies the second.
    Copies(bool),
    Unknown,
}

pub(super) fn known(function: &TFuncRef, in_library: bool) -> Foreign {
    // Every symbol begins with `_`, before the name in C.
    let symbol = function.target_sym.strip_prefix('_').unwrap_or(&function.target_sym);
    let on_numbers = || function.param_types.iter().chain([&function.return_type]).all(Type::is_numeric);
    match in_library {
        true => in_std(symbol),
        false if is_math(symbol) && !function.variadic && on_numbers() => Foreign::Reads,
        false => Foreign::Unknown,
    }
}

fn is_math(symbol: &str) -> bool {
    matches!(
        symbol,
        "sqrt" | "cbrt" | "hypot" | "pow" | "exp" | "exp2" | "expm1" | "log" | "log2" | "log10" | "log1p" | "sin"
            | "cos" | "tan" | "asin" | "acos" | "atan" | "atan2" | "sinh" | "cosh" | "tanh" | "asinh" | "acosh"
            | "atanh" | "floor" | "ceil" | "round" | "trunc" | "fabs" | "fmod" | "remainder" | "copysign" | "fma"
            | "fmin" | "fmax" | "rint" | "nearbyint"
    )
}

/// By the name in C. `std` declares some of them under other names.
fn in_std(symbol: &str) -> Foreign {
    match symbol {
        math if is_math(math) => Foreign::Reads,
        "strlen" | "strcmp" | "strncmp" | "memcmp" | "atoll" | "atof" | "qed_fmt_parse" => Foreign::Reads,
        "access" | "qed_fs_is_file" | "qed_fs_is_dir" => Foreign::Reads,
        "qed_time_unix" | "qed_time_unix_ms" | "qed_time_monotonic_ms" => Foreign::Reads,
        "qed_atomic_load" | "qed_channel_len" | "qed_tcp_port" | "qed_thread_cpus" => Foreign::Reads,
        "memchr" | "strchr" | "strstr" => Foreign::Finds,
        "strtod" => Foreign::Ends,
        "qed_fmt_number" | "qed_time_iso_utc" => Foreign::Fills(1),
        "qed_fmt_fixed" => Foreign::Fills(2),
        "memcpy" | "memmove" => Foreign::Copies(true),
        "memset" => Foreign::Copies(false),
        _ => Foreign::Unknown,
    }
}
