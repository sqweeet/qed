//! The C functions a contract may call. Any other may do everything.

pub(super) enum Foreign {
    /// Only reads, and returns a number.
    Reads,
    /// Only reads, and returns a place inside its first argument.
    Finds,
    /// Writes into one argument and returns a number.
    Fills(usize),
    /// Fills its first argument and returns it. True if it copies the second.
    Copies(bool),
    Unknown,
}

/// By the name in C. `std` declares some of them under other names.
pub(super) fn known(symbol: &str) -> Foreign {
    match symbol.strip_prefix('_').unwrap_or(symbol) {
        "strlen" | "strcmp" | "strncmp" | "memcmp" | "atoll" | "atof" | "qed_fmt_parse" => Foreign::Reads,
        "sqrt" | "cbrt" | "hypot" | "pow" | "exp" | "exp2" | "expm1" | "log" | "log2" | "log10" | "log1p" | "sin"
        | "cos" | "tan" | "asin" | "acos" | "atan" | "atan2" | "sinh" | "cosh" | "tanh" | "asinh" | "acosh"
        | "atanh" | "floor" | "ceil" | "round" | "trunc" | "fabs" | "fmod" | "remainder" | "copysign" | "fma"
        | "fmin" | "fmax" | "rint" | "nearbyint" => Foreign::Reads,
        "access" | "qed_fs_is_file" | "qed_fs_is_dir" => Foreign::Reads,
        "qed_time_unix" | "qed_time_unix_ms" | "qed_time_monotonic_ms" => Foreign::Reads,
        "qed_atomic_load" | "qed_channel_len" | "qed_tcp_port" | "qed_thread_cpus" => Foreign::Reads,
        "memchr" | "strchr" | "strstr" => Foreign::Finds,
        "strtod" | "qed_fmt_number" | "qed_time_iso_utc" => Foreign::Fills(1),
        "qed_fmt_fixed" => Foreign::Fills(2),
        "memcpy" | "memmove" => Foreign::Copies(true),
        "memset" => Foreign::Copies(false),
        _ => Foreign::Unknown,
    }
}
