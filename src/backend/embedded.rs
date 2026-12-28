//! C code that ships inside qedc: the native halves of standard modules.
//! Only the units a program needs are compiled.
use crate::syntax::loader::NativeModules;

/// A C translation unit known by its text rather than by a path.
pub(super) struct Unit {
    pub name: &'static str,
    pub source: &'static str,
}

pub(super) fn units(modules: NativeModules) -> Vec<Unit> {
    [
        (modules.net, "net", include_str!("net_adapter.c")),
        (modules.fs, "fs", include_str!("fs_adapter.c")),
        (modules.time, "time", include_str!("time_adapter.c")),
        (modules.random, "random", include_str!("random_adapter.c")),
    ]
    .into_iter()
    .filter(|(enabled, ..)| *enabled)
    .map(|(_, name, source)| Unit { name, source })
    .collect()
}
