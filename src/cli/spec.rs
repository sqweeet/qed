pub const QED_LLM_SPEC: &str = r#"# QED Language Specification v0.2 (LLM Reference)

QED (`.qed`, compiler `qedc`) is a statically typed, C-compatible systems language compiling natively to **ARM64 macOS** and **x86_64 Linux** (`--target arm64-macos | x86_64-linux`, auto-detected by default) with built-in **formal verification** (`requires`, `ensures`, `invariant`, `prove`, slice bounds proofs), **direct C FFI** (`extern fn`), a **standard library (`std/`)**, and **release hardening (`--safe`)**.

## 1. CLI Commands
- `qedc verify <file.qed> [--strict] [--json]` — Type-check & formally verify contracts/proofs/bounds.
- `qedc build <file.qed> [extra.c ...] [-o out] [-l<lib>] [-framework <Name>] [--emit-asm out.s] [--strict] [--safe] [--safe-seed <N>] [--no-opt] [--json]`
- `qedc run <file.qed> [extra.c ...] [-l<lib>] [--strict] [--safe] [--no-opt] [--json]`
- `qedc test <file.qed> [extra.c ...] [-l<lib>] [--strict] [--safe] [--no-opt] [--json]` — Run all `test "..."` blocks.
- `qedc asm <file.qed> [--target <t>] [--strict] [--safe] [--no-opt]` — Print generated native assembly.
- `qedc spec` — Print this specification.

Tip for LLMs: pass `--json` to get structured diagnostics (`code`, `file`, `line`, `col`, `message`, `hint`, `counterexample`).

## 2. Types
- Primitives: `int` (i64), `u8` / `byte` (0..255), `float` (f64), `bool`, `str` (C `const char*`), `ptr` (C `void*`), `void`.
- `i32` — valid ONLY in `extern fn` signatures for C `int` (auto-converts to/from `int`).
- Raw C pointers: `*int`, `*float`, `*u8` (1-byte stride!), `*str`, `*MyStruct`.
- Safe length-tracked slices: `int[]`, `float[]`, `u8[]` with `.len`, `.ptr`, and SMT-proven bounds!
- User types: `struct Name { field: Type; }` (heap pointer `*Name`) and `enum Name { A, B = 5, C }`.
- Explicit casts: `x as float`, `f as int`, `n as u8`, `b as int`, `s as *u8`, `buf as str`, `p as ptr`.

## 3. Syntax (C-like, semicolons required)
### Imports & Standard Library
```
import std/fs;                // fs.read_file, fs.write_file, fs.exists
import std/str as s;          // s.len, s.concat, s.starts_with, s.contains, s.to_int, s.byte_at
import std/math;              // math.PI, math.sqrt, math.clamp_i, math.abs_i, math.min_i, math.max_i
import std/io;                // io.read_line, io.write_byte
import std/os;                // os.exit, os.getenv_or, os.unix_time
import local_mod;             // loads local_mod.qed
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

### Safe Slices (`T[]`) vs Raw C Buffers (`*T`)
```
let nums = [10, 20, 30];       // int[], nums.len == 3
let buf = make float[16];      // zeroed float[], buf.len == 16, buf.ptr is *float for C FFI
let raw = new u8[64];          // raw *u8 (1-byte elements, calloc)
free(nums); free(buf); free(raw);
```

### Entry Points, Structs, C FFI & Tests
- `fn main()` / `fn main() -> int` / `fn main(argc: int, argv: *str) -> int`
- `struct Vec2 { x: float; y: float; }` → `let v = new Vec2 { x: 1.0, y: 2.0 }; v.x = 3.0; free(v);`
- `extern fn sqrt(x: float) -> float;` / `extern "c_sym" fn name(...) -> i32;`
- Builtins: `print(...)`, `println(...)`, `assert(cond, "msg");`, `free(p);`, `test "name" { ... }`.

## 4. Formal Verification (Built-in SMT-lite Prover)
- `requires <bool>` / `ensures <bool>` (using `result`) / `invariant <bool>` / `prove(<bool>);`.
- Integer `/` and `%` automatically verify `divisor != 0` (`E0404`).
- Indexing a safe slice `arr[i]` automatically verifies `0 <= i && i < arr.len` (`E0405`), producing a concrete counterexample on off-by-one bugs!
- Hybrid mode (default): disproven obligations fail with a counterexample; unprovable ones get fast runtime checks. `--strict` requires 100% static proofs.

## 5. Optimizer & Release Hardening (`--safe`)
- By default, `qedc` runs IR constant folding, algebraic simplification, power-of-two shift reduction, dead code elimination, register fast paths, and assembly peephole optimization (disable with `--no-opt`).
- `--safe` (with optional `--safe-seed <N>`) hardens the binary: Control Flow Flattening + opaque predicates + MBA constant encoding + compile-time rolling-XOR string encryption + internal symbol hiding & linker strip + stack frame zeroing on return.
"#;
