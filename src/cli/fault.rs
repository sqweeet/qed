//! Programs that the system stopped.
use std::process::ExitStatus;

pub(super) struct Fault {
    pub text: String,
    /// The exit code that a shell reports for it.
    pub code: i32,
}

/// None for a program that ended by itself.
#[cfg(unix)]
pub(super) fn of(status: ExitStatus) -> Option<Fault> {
    let signal = std::os::unix::process::ExitStatusExt::signal(&status)?;
    let text = match signal {
        4 | 5 => "stopped by an illegal instruction".to_string(),
        6 => "aborted".to_string(),
        8 => "stopped by an arithmetic fault".to_string(),
        9 => "killed".to_string(),
        7 | 10 | 11 => "stopped by a memory fault: a read through null, or a recursion that is too deep".to_string(),
        _ => format!("stopped by signal {signal}"),
    };
    Some(Fault { text, code: 128 + signal })
}

/// Windows ends a program with the status of the exception as its exit code.
#[cfg(not(unix))]
pub(super) fn of(status: ExitStatus) -> Option<Fault> {
    let code = status.code()?;
    let text = match code as u32 {
        0xC000_0005 | 0xC000_00FD => "stopped by a memory fault: a read through null, or a recursion that is too deep",
        0xC000_001D => "stopped by an illegal instruction",
        0xC000_0094 => "stopped by an arithmetic fault",
        _ => return None,
    };
    Some(Fault { text: text.to_string(), code })
}
