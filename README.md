# QED

**QED** (*Quod Erat Demonstrandum*) is a statically typed, C-compatible systems programming language with **built-in formal verification**, **native code generation** (**ARM64 macOS**, **x86_64 Linux** & **x86_64 Windows**), **direct C FFI**, **release binary hardening (`--safe`)**, and **LLM-first tooling** — implemented in pure Rust with **zero external dependencies**.

---

## Why QED?

- **Compile-time mathematical proofs** — write `requires`, `ensures`, `invariant`, and `prove` right in your code. A built-in linear arithmetic & integer branch-and-bound solver verifies contracts, division safety (`E0404`), and slice bounds (`E0405`), printing **concrete counterexamples** when a bug exists.
- **Real native binaries, no VM, no LLVM dependency** — `qedc` emits native **ARM64 Mach-O** (Apple Silicon), **x86_64 Linux ELF** (System V AMD64 ABI) and **x86_64 Windows PE64/COFF** (Microsoft x64 ABI) assembly directly, with an IR + assembly optimizer (`src/opt/`).
- **Direct C interoperability** — call any `libc`/POSIX or custom C library via `extern fn`, link `.c` files and `-l<lib>` / `-framework <Name>` directly on the command line.
- **Smart Zero-GC Memory Management** — deterministic lexical ownership (auto-free on every scope exit, early `return`, `break`, `continue`), deep struct drops (`own` fields & slices), `defer` for OS/C handles, O(1) bump-pointer `arena` blocks, and compile-time checks for Use-After-Free/Move (`E0406`), Double-Free (`E0407`), and Arena Escape (`E0408`).
- **Built-in binary hardening (`--safe`)** — optional release protection pass featuring Control Flow Flattening (CFF), opaque predicates, MBA constant encoding, compile-time rolling-XOR string encryption, internal symbol hiding + linker stripping, stack frame zeroing, and heap zeroization before `free`.
- **LLM-first developer experience** — `qedc spec` outputs a compact language reference; `--json` emits machine-readable diagnostics (`code`, `file`, `line`, `col`, `hint`, `counterexample`); built-in `test "..."` runner requires no external framework.

---

## Quick Taste

### Formal Verification with Concrete Counterexamples

```qed
fn clamp(x: int, lo: int, hi: int) -> int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    if x < lo { return lo; }
    if x > hi { return hi; }
    return x;
}

fn sum_slice(arr: int[]) -> int {
    let total = 0;
    for x in arr {
        total += x; // Bounds 0 <= i < arr.len proven statically (0 runtime checks!)
    }
    return total;
}

fn main() -> int {
    let nums = [10, 20, 30, 40]; // auto-freed on scope exit!
    prove(nums.len == 4);
    println(f"clamp={clamp(150, 0, 100)}, sum={sum_slice(nums)}");
    return 0;
}
```

### Zero-GC Ownership, `defer` & `arena`

```qed
fn process_batch() -> int {
    let f = fopen("data.bin", "rb");
    if f == null { return -1; }
    defer fclose(f); // guaranteed LIFO execution on every exit path

    let sum = 0;
    arena scratch {
        // O(1) bump-pointer allocations; entire arena freed in bulk on exit
        let buf = make int[4096];
        buf[0] = 42;
        sum = buf[0];
    } // returning a pointer from `scratch` is rejected at compile time (E0408)!
    return sum;
}
```

Forget `if x > hi { return hi; }` and `qedc` rejects the code at compile time with an exact counterexample:

```text
error[E0401]: postcondition `result >= lo && result <= hi` could not be verified
  counterexample: x = 1, lo = 0, hi = 0
```

---

## Features at a Glance

| Area | Capabilities |
| :--- | :--- |
| **Targets** | `arm64-macos` (Apple Silicon Mach-O), `x86_64-linux` (ELF PIE/PLT), `x86_64-windows` (PE64/COFF, Microsoft x64 ABI; aliases `win64`/`windows`/`x64-windows`), auto-detected or `--target <t>` |
| **Type System** | `int` (i64), `u8`/`byte`, `float` (f64), `bool`, `str` (`s.len`, `+`, `f"..."`), `ptr`, `*T`, safe length-tracked slices `T[]`, `struct` + `impl` methods, `enum`, exhaustive `match` (`E0319`), `const`, compile-time **generics** (`Vec<T>`, `fn f<T>`), `i32` FFI |
| **Formal Prover** | `requires`, `ensures`, `invariant`, `prove`, `for i in 0..n` / `for x in arr` auto-invariants, automatic div-by-zero (`E0404`), slice bounds & `len >= 0` (`E0405`), null-deref (`E0409`), `Hybrid` and `--strict` modes |
| **Smart Memory** | Lexical RAII auto-drop (no GC, no `'a` lifetimes), owning struct fields (`own *T` & `T[]` auto-drop on destroy & overwrite; plain `*T` is raw C non-owning), `move`, `defer`, O(1) `arena` bump allocator, static UAF/escaping-borrow (`E0406`), Double-Free (`E0407`) & Arena Escape (`E0408`) checks |
| **Optimizer** | IR constant folding, algebraic simplification, power-of-two shift reduction, dead code elimination, register fast paths, ARM64/x86_64 assembly peephole (`--no-opt` to disable) |
| **Hardening (`--safe`)** | Control Flow Flattening + decoy blocks, 64-bit opaque predicates, MBA/XOR integer encoding, rolling-XOR string encryption, internal symbol hiding (`Lfn_*`) + strip, stack zeroing |
| **C FFI** | `extern fn`, `extern "sym" fn`, direct `.c` compilation/linking, `-l<lib>`, `-L<dir>`, `-framework <Name>` |
| **Projects & Imports** | Cargo-like `qed.toml` manifest (`qedc new`/`init`/`build`/`run`/`test`), local `path` & `git` dependencies (`.qed/deps/` + `qed.lock`), dot/slash paths (`std.vec`/`std/vec`), selective imports (`import std/math { clamp_i, PI };`), `src/`-root resolution |
| **Standard Library** | `std/math`, `std/str`, `std/fs`, `std/os`, `std/io`, `std/vec` (`Vec<T>`) |
| **Editor Support** | Tree-sitter grammar (ABI 14) and Zed extension in [`editors/`](editors/) |

---

## Getting Started

### Prerequisites

- Rust toolchain (`rustc` >= 1.75, `cargo`)
- System C linker (`clang` on macOS, `cc`/`gcc` on Linux, `gcc` from MinGW-w64/UCRT on Windows)

### Build `qedc`

```bash
git clone https://github.com/sqweeet/qed.git
cd qed
cargo build --release
cargo test
```

The compiled compiler binary is at `./target/release/qedc`. Optionally add it to your `PATH` (e.g. symlink to `/usr/local/bin/qedc`).

---

## Projects & Package Management (`qed.toml`)

QED includes a zero-dependency Cargo-like project workflow:

```bash
qedc new myapp
cd myapp
qedc run                  # auto-discovers qed.toml and runs src/main.qed
qedc run -- arg1 arg2     # forwards arguments to main(argc, argv)
qedc test                 # runs all test "..." blocks
qedc build                # outputs build/myapp
```

Example `qed.toml`:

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
# json = { git = "https://github.com/user/qed-json.git", rev = "main" }
```

Imports support both `/` and `.` separators, namespace aliases, selective direct symbol imports, project-root `src/` paths, and `qed.toml` dependencies:

```qed
import std/vec { Vec, new_vec };     // bring symbols directly into scope
import std.math { clamp_i, PI };     // dot or slash separators both work
import utils;                        // resolves [dependencies].utils (auto-links its c_files/libs)
import net/http as http;             // resolves relative to current dir or <project>/src/
```

---

## CLI Reference

```bash
qedc new    <name> [--lib]
qedc init   [--lib]
qedc verify [file.qed] [--strict] [--json]
qedc build  [file.qed] [extra.c ...] [-o <out>] [--emit-asm <file.s>] [--target <t>] [-l<lib>] [-framework <Name>] [--strict] [--safe] [--safe-seed <N>] [--no-opt] [--json]
qedc run    [file.qed] [extra.c ...] [--target <t>] [-l<lib>] [--strict] [--safe] [--no-opt] [--json] [-- <program args...>]
qedc test   [file.qed] [extra.c ...] [--target <t>] [-l<lib>] [--strict] [--safe] [--no-opt] [--json]
qedc asm    [file.qed] [--target <t>] [--strict] [--safe] [--safe-seed <N>] [--no-opt]
qedc spec   # Prints compact LLM-friendly language specification
```

### Run the Included Examples

```bash
# Hello World
./target/release/qedc run examples/hello/main.qed

# Strict formal verification + built-in unit tests (0 runtime checks)
./target/release/qedc verify examples/verified/main.qed --strict
./target/release/qedc test examples/verified/main.qed --strict

# Direct C FFI with structs, floats, and C helper compilation
./target/release/qedc run examples/c_ffi/main.qed examples/c_ffi/native.c -lm --strict

# Native XOR neural network trained from scratch
./target/release/qedc run examples/neural_net/xor_net.qed -lm

# Strictly verified & hardened CLI wordcount tool (std/fs + std/str + argv)
./target/release/qedc build examples/wordcount/main.qed --strict --safe -o wc_qed
./wc_qed README.md
```

---

## Performance & Hardening

### Recursive `fib(38)` Benchmark (Apple Silicon ARM64)

| Compiler | Time (best of 4 runs) |
| :--- | ---: |
| **QED (`qedc`, optimized)** | **121.8 ms** |
| C (`clang -O0`) | 107.9 ms |
| C (`clang -O3`) | 55.0 ms |

### Hardened Binary Inspection (`--safe`)

Building `examples/wordcount/main.qed --strict --safe` on `x86_64-linux`:

```text
$ file wc_qed
wc_qed: ELF 64-bit LSB pie executable, x86-64, dynamically linked, stripped

$ nm wc_qed
nm: wc_qed: no symbols

$ strings wc_qed | grep -c "checksum:"
0
```

All user string literals are decrypted lazily in memory at runtime, internal functions are renamed to local labels and stripped, control flow is flattened into a randomized state machine, and stack frames are zeroed before returning.

---

## Architecture

The compiler follows a clean modular pipeline with zero external crates:

```text
src/
├── main.rs            # Entry point
├── lib.rs             # Public API (verify_file, compile_to_asm, compile_to_binary)
├── cli/               # Subcommands (new/init/build/run/test/verify/asm/spec), flag parsing
├── pkg/               # Zero-dep TOML parser, qed.toml manifest, path/git dep resolver & lockfile
├── diagnostics/       # Source spans, structured errors (E01xx–E05xx), JSON output
├── syntax/            # Lexer, AST, recursive-descent parser, module/std loader
├── sema/              # Symbol collection, type checker, typed IR
├── prover/            # Symbolic execution, exact rational linear algebra, SMT-lite solver
├── memory/            # Ownership analysis, UAF/Double-Free/Escape checks, RAII/defer/arena lowering
├── opt/               # Constant folding, algebraic simplification, DCE, asm peephole
├── protect/           # `--safe` hardening: CFF, opaque predicates, MBA, string crypto, symbol hiding
└── backend/
    ├── arm64/         # Apple Silicon ARM64 macOS (Mach-O, AAPCS64)
    ├── x86_64/        # Linux x86_64 ELF (System V AMD64 ABI, Intel syntax, PIE/PLT)
    └── x86_64_win/    # Windows x86_64 PE64/COFF (Microsoft x64 ABI, Intel syntax, shadow space)
std/                   # Standard library modules (math, str, fs, os, io)
examples/              # Working programs (hello, verified, wordcount, c_ffi, neural_net)
editors/               # Tree-sitter grammar & Zed editor extension
tests/                 # End-to-end native compilation, verification & binary-hardening tests
```

---

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
