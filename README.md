# QED

A statically typed, C-compatible systems programming language with built-in formal verification, zero-GC memory management, and native code generation for **ARM64 macOS**, **x86_64 Linux**, and **x86_64 Windows** — implemented in pure Rust with zero external dependencies.

## Install

Requires Rust (`rustc >= 1.75`) and a system C linker (`clang` on macOS, `cc`/`gcc` on Linux, MinGW-w64 `gcc` on Windows).

```bash
git clone https://github.com/sqweeet/qed.git
cd qed
cargo build --release
```

The compiler binary is built at `./target/release/qedc` (or `target\release\qedc.exe` on Windows).

Optional global install (macOS / Linux):

```bash
ln -sf "$(pwd)/target/release/qedc" /usr/local/bin/qedc
```

Run tests:

```bash
cargo test
```

## Quick Start

```bash
qedc new myapp
cd myapp
qedc run
qedc test
qedc build
```

Example (`src/main.qed`):

```qed
import std.math { clamp_i };

fn sum(arr: int[]) -> int {
    let total = 0;
    for x in arr {
        total += x; // bounds proven statically
    }
    return total;
}

fn main() -> int {
    let nums = [10, 20, 30, 40]; // auto-freed on scope exit
    prove(nums.len == 4);
    println(f"clamped={clamp_i(150, 0, 100)}, sum={sum(nums)}");
    return 0;
}
```

## Projects (`qed.toml`)

```toml
[package]
name = "myapp"
version = "0.1.0"
entry = "src/main.qed"

[build]
strict = true
safe = false
c_files = ["c_src/helper.c"]
libs = ["m"]

[dependencies]
utils = { path = "../utils" }
# lib = { git = "https://github.com/user/repo.git", rev = "main" }
```

Imports support `/` or `.`, aliases, selective symbol imports, `src/`-root paths, and `[dependencies]`:

```qed
import std/vec { Vec, new_vec };
import std.math as m;
import utils;
```

## CLI

```bash
qedc new    <name> [--lib]
qedc init   [--lib]
qedc run    [file.qed] [extra.c ...] [--strict] [--safe] [--target <t>] [-- <args...>]
qedc build  [file.qed] [extra.c ...] [-o <out>] [--strict] [--safe] [--target <t>]
qedc test   [file.qed] [extra.c ...] [--strict] [--safe]
qedc verify [file.qed] [--strict] [--json]
qedc asm    [file.qed] [--target <t>] [--strict] [--safe]
qedc spec   # compact language specification for LLMs
```

Targets (`--target`): `arm64-macos`, `x86_64-linux`, `x86_64-windows` (`win64`). Auto-detected by default.

## Highlights

- **Formal Verification** — `requires`, `ensures`, `invariant`, `prove`, div-by-zero, slice bounds & null-deref checks with concrete counterexamples (`--strict` for 100% static proofs).
- **Zero-GC Memory** — lexical RAII auto-drop, `own` fields/params, `move`, `defer`, O(1) `arena` bump allocator, static UAF/double-free/escape checks.
- **Direct C FFI** — `extern fn`, direct `.c` file linking, `-l<lib>` / `-framework <Name>`.
- **Release Hardening (`--safe`)** — control-flow flattening, opaque predicates, MBA constants, encrypted strings, symbol stripping, stack/heap zeroing.
- **Standard Library** — `std/math`, `std/str`, `std/fs`, `std/os`, `std/io`, `std/vec` (`Vec<T>`).
- **LLM Tooling** — `qedc spec` and structured `--json` diagnostics (`code`, `file`, `line`, `col`, `hint`, `counterexample`).

## Documentation

See [`GUIDE.md`](GUIDE.md) for the complete language reference (types, memory/ownership rules, formal verification, `qed.toml`, C FFI, standard library, `--safe`, and error codes).

## License

[Apache-2.0](LICENSE)
