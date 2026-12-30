//! C code that ships inside qedc: the runtime and the native halves of standard
//! modules. Only the units a program needs are compiled.
use crate::syntax::loader::NativeModules;

/// A C translation unit known by its text rather than by a path.
pub(super) struct Unit {
    pub name: &'static str,
    pub source: &'static str,
}

/// Numbers as text for std/fmt.
const FMT: &str = concat!(
    "#define __USE_MINGW_ANSI_STDIO 1\n",
    "typedef unsigned long long u64;\n",
    include_str!("runtime/float.h"),
    include_str!("fmt_adapter.c"),
);

/// Formats text for print and f-strings, whatever the backend.
pub const RUNTIME: &str = concat!(
    "/* QED runtime: text output. */\n",
    "#include <math.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\n",
    include_str!("runtime/memory.h"),
    "\n",
    include_str!("runtime/float.h"),
    "\n",
    include_str!("runtime/format.c"),
    include_str!("runtime/tests.c"),
);

/// Connections, with more text behind them: TLS looks inside of a connection.
macro_rules! tcp {
    ($($more:expr),*) => {
        concat!(
            include_str!("tcp_adapter.c"),
            include_str!("waiter/types.h"),
            include_str!("waiter/epoll.h"),
            include_str!("waiter/kqueue.h"),
            include_str!("waiter/poll.h"),
            include_str!("waiter/waiter.c"),
            $($more),*
        )
    };
}

pub(super) fn units(modules: NativeModules, runtime: bool) -> Vec<Unit> {
    [
        (runtime, "runtime", RUNTIME),
        (modules.net, "net", include_str!("net_adapter.c")),
        (modules.fs, "fs", include_str!("fs_adapter.c")),
        (modules.time, "time", include_str!("time_adapter.c")),
        (modules.random, "random", include_str!("random_adapter.c")),
        (modules.fmt, "fmt", FMT),
        (modules.os, "os", include_str!("os_adapter.c")),
        (modules.thread, "thread", include_str!("thread_adapter.c")),
        (modules.tcp && !modules.tls, "tcp", tcp!()),
        (modules.tls, "tls", tcp!(include_str!("tls_adapter.c"))),
    ]
    .into_iter()
    .filter(|(enabled, ..)| *enabled)
    .map(|(_, name, source)| Unit { name, source })
    .collect()
}
