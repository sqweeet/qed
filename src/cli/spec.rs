pub const QED_LLM_SPEC: &str = r#"# QED Language Specification v0.2 (LLM Reference)

QED (`.qed`, compiler `qedc`) is a statically typed, C-compatible systems language compiling natively to **ARM64 macOS**, **x86_64 Linux**, and **x86_64 Windows** (`--target arm64-macos | x86_64-linux | x86_64-windows`, aliases `win64` / `windows` / `x64-windows`, auto-detected by default) with built-in **formal verification** (`requires`, `ensures`, `invariant`, `prove`, slice bounds proofs), **direct C FFI** (`extern fn`), a **standard library (`std/`)**, and **release hardening (`--safe`)**.

## 1. CLI Commands & Projects (`qed.toml`)
- `qedc new <name> [--lib]` / `qedc init [--lib]` — Scaffold a new QED application or library with `qed.toml` and `src/main.qed` (or `src/lib.qed`).
- `qedc verify [file.qed] [--strict] [--json]` — Type-check & formally verify contracts/proofs/bounds.
- `qedc build [file.qed] [extra.c ...] [-o out] [-l<lib>] [-framework <Name>] [--emit-asm out.s] [--strict] [--safe] [--safe-seed <N>] [--no-opt] [--json]`
- `qedc run [file.qed] [extra.c ...] [-l<lib>] [--strict] [--safe] [--no-opt] [--json] [-- <program args...>]`
- `qedc test [file.qed] [extra.c ...] [-l<lib>] [--strict] [--safe] [--no-opt] [--json]` — Run all `test "..."` blocks.
- `qedc asm [file.qed] [--target <t>] [--strict] [--safe] [--no-opt]` — Print generated native assembly.
- `qedc spec` — Print this specification.

When `[file.qed]` is omitted, `qedc` automatically walks upward to find `qed.toml` (using `[package].entry`, `[build]` defaults `strict`/`safe`/`target`/`c_files`/`libs`/`frameworks`, and `[dependencies]` with `path = "..."` or `git = "..."` + optional `rev`/`branch`/`tag`). `qedc build` outputs `build/<name>` by default.

Tip for LLMs: pass `--json` to get structured diagnostics (`code`, `file`, `line`, `col`, `message`, `hint`, `counterexample`).

## 2. Types
- Primitives: `int` (i64), `u8` / `byte` (0..255), `float` (f64), `bool`, `str` (C `const char*`), `ptr` (C `void*`), `void`.
- `i32` — valid ONLY in `extern fn` signatures for C `int` (auto-converts to/from `int`).
- Raw C pointers: `*int`, `*float`, `*u8` (1-byte stride!), `*str`, `*MyStruct`.
- Safe length-tracked slices: `int[]`, `float[]`, `u8[]` with `.len`, `.ptr`, and SMT-proven bounds!
- User types: `struct Name { field: Type; }` (heap pointer `*Name`) and `enum Name { A, B = 5, C }`.
- Explicit casts: `x as float`, `f as int`, `n as u8`, `b as int`, `s as *u8`, `buf as str`, `p as ptr`.

## 3. Syntax (C-like, semicolons required)
### Imports, Packages & Standard Library
```
import std/fs;                          // namespace import: fs.read_file, fs.write_file, fs.exists
import std.str as s;                    // dot or slash paths + alias: s.len, s.contains
import std/math { clamp_i, PI };        // selective direct imports (functions, consts, structs, enums, generics)
import std/vec { Vec, new_vec };        // generic Vec<T>: new_vec<int>(), v.push(x), v.get(i), v.pop()
import std/io;                          // io.read_line, io.write_byte
import std/os;                          // os.exit, os.getenv_or, os.unix_time
import mydep;                           // package from qed.toml [dependencies] (resolves src/lib.qed)
import mydep/submod { helper };         // submodule from dependency package
import utils/log;                       // resolves relative to current file OR <project_root>/src/
```

### Constants, Enums, Match & Bitwise
```
const MASK: int = 0xFF;
const BITS = 0b1010_0101;
const NL = '\n';

enum Mode { Fast, Safe }

match mode {
    Mode.Fast => { println("fast"); }
    Mode.Safe => { println("safe"); }
} // compiler enforces exhaustiveness on enums (or `_ => { ... }`)
```
- Bitwise operators (on `int` / `u8`): `&`, `|`, `^`, `~`, `<<`, `>>`, plus `&=`, `|=`, `^=`, `<<=`, `>>=`.

### Safe Slices (`T[]`), Ownership (RAII), `defer` & `arena`
```
let nums = [10, 20, 30];       // int[], nums.len == 3 — auto-freed on scope exit / early return!
let buf = make float[16];      // zeroed float[], buf.ptr is *float for C FFI — auto-freed!
let raw = new u8[64];          // raw *u8 (1-byte elements, calloc) — auto-freed!
let moved = move nums;         // transfers ownership (using `nums` after move is E0406!)
```
- **Zero-GC Lexical Ownership (RAII):** heap values (`T[]`, `new T[n]`, `new Struct`) are automatically freed on every scope exit, early `return`, `break`, and `continue` (no manual `free()` needed; manual `free()` is still supported and statically checked!).
- **Borrow by default, `own` to consume:** function params borrow by default; mark `fn take(own x: int[])` to transfer ownership.
- **Struct field ownership (`own` vs raw `*T`):** `T[]` slice fields and `own field: *T` fields are **owning** — QED recursively auto-drops them on struct destruction AND drops the old value whenever the field is overwritten (`s.field = new_val`). Plain `field: *T` (without `own`) is a **raw non-owning C pointer** (for linked lists `next: *Node`, views, and C FFI) and is NOT auto-freed when the struct drops.
- **Escaping borrow checks:** storing a borrow into an outer variable (`{ let a = ...; keep = a; }`), returning a borrowed alias / local `.ptr`, or using an alias after its owner is freed/moved/overwritten are rejected at compile time (`E0406`); use `move` to transfer ownership.
- **`defer <stmt>` / `defer { ... }`:** deterministic LIFO cleanup for OS/C resources (`defer fclose(f);`).
- **`arena [name] { ... }`:** O(1) bump-pointer region allocator (auto-grows in 64KB chunks, freed in bulk on exit; returning or escaping an arena pointer is a compile-time error `E0408`).
- **Static Memory Safety Proofs:** Use-After-Free / Use-After-Move (`E0406`), Double-Free / Free-of-Arena (`E0407`), Arena Escape (`E0408`). Under `--safe`, dropped slices/structs/arenas are zeroed before `free`.

### Loops, Strings, Methods & Generics
- **Range & slice loops (auto-proven bounds!):** `for i in 0..arr.len { sum += arr[i]; }` and `for x in arr { sum += x; }` automatically synthesize `invariant` facts so `--strict` proves `0 <= i < arr.len` with zero boilerplate.
- **Strings out-of-the-box:** `s.len`, `"a" + "b"` concatenation, and `f"x={x}, name={name}"` format strings (auto-freed via RAII or allocated in active `arena`).
- **Methods (`impl`):** `impl Vec2 { fn len_sq(self) -> float { return self.x * self.x + self.y * self.y; } }` called as `v.len_sq()` (supports `own self`, contracts, and chaining `v.add(u).len_sq()`).
- **Compile-time Generics (monomorphized):** `struct Box<T> { val: T; }`, `impl<T> Box<T> { ... }`, `fn id<T>(x: T) -> T { return x; }`, instantiated via `new Box<int> { val: 1 }`, `id<int>(42)`, `vec.new_vec<float>()`.

### Entry Points, Structs, C FFI & Tests
- `fn main()` / `fn main() -> int` / `fn main(argc: int, argv: *str) -> int`
- `struct Vec2 { x: float; y: float; }` → `let v = new Vec2 { x: 1.0, y: 2.0 }; v.x = 3.0; free(v);`
- `extern fn sqrt(x: float) -> float;` / `extern "c_sym" fn name(...) -> i32;`
- Builtins: `print(...)`, `println(...)`, `assert(cond, "msg");`, `free(p);`, `test "name" { ... }`.

## 4. Formal Verification (Built-in SMT-lite Prover)
- `requires <bool>` / `ensures <bool>` (using `result`) / `invariant <bool>` / `prove(<bool>);`.
- Integer `/` and `%` automatically verify `divisor != 0` (`E0404`).
- Indexing a safe slice `arr[i]` automatically verifies `0 <= i && i < arr.len` (`E0405`); `make T[n]` / `new T[n]` automatically verify `n >= 0` (`E0405`); dereferencing a statically known `null` pointer fails with `E0409`.
- Hybrid mode (default): disproven obligations fail with a counterexample; unprovable ones get fast runtime checks. `--strict` requires 100% static proofs.

## 5. Optimizer & Release Hardening (`--safe`)
- By default, `qedc` runs a multi-pass optimizing pipeline: constant folding & reassociation, algebraic/shift strength reduction, dead code & dead store elimination, control-flow-aware constant/copy propagation, small-function inlining, tail-recursion & associative accumulator-recursion elimination (TCO), loop-weighted register allocation (ARM64 `x19..x28`/`d8..d15` + leaf `x12..x15`/`d16..d31`; x86_64 Linux `rbx`/`r12..r15` + leaf `xmm8..xmm15`; x86_64 Windows `rbx`/`rsi`/`rdi`/`r12..r15` + leaf `xmm2..xmm5`, honoring the Microsoft x64 ABI positional argument registers and mandatory 32-byte shadow space), leaf-frame omission, shrink-wrapping, bottom-tested loop rotation, zero-spill fast codegen, and target assembly peephole (disable with `--no-opt`).
- `--safe` (with optional `--safe-seed <N>`) hardens the binary: Control Flow Flattening + opaque predicates + MBA constant encoding + compile-time rolling-XOR string encryption + internal symbol hiding & linker strip + stack frame zeroing on return.
"#;
