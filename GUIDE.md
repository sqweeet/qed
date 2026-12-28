# QED Language Documentation

Complete reference for the **QED** programming language (`.qed`, compiler `qedc`).

## Table of Contents

1. [Lexical Rules & Literals](#1-lexical-rules--literals)
2. [Types & Explicit Casts](#2-types--explicit-casts)
3. [Variables, Constants & Operators](#3-variables-constants--operators)
4. [Control Flow & Loops](#4-control-flow--loops)
5. [Functions, Entry Points & Built-ins](#5-functions-entry-points--built-ins)
6. [Structs, Methods (`impl`), Enums & Generics](#6-structs-methods-impl-enums--generics)
7. [Strings & Format Strings](#7-strings--format-strings)
8. [Memory Management (Zero-GC RAII, `move`, `defer`, `arena`)](#8-memory-management-zero-gc-raii-move-defer-arena)
9. [Formal Verification (`requires`, `ensures`, `invariant`, `prove`)](#9-formal-verification-requires-ensures-invariant-prove)
10. [Modules, Imports & `qed.toml` Projects](#10-modules-imports--qedtoml-projects)
11. [C Interoperability (FFI)](#11-c-interoperability-ffi)
12. [Standard Library (`std/`)](#12-standard-library-std)
13. [Built-in Tests (`test`)](#13-built-in-tests-test)
14. [CLI, Targets, Optimizer & `--safe` Hardening](#14-cli-targets-optimizer----safe-hardening)
15. [Error Codes Reference](#15-error-codes-reference)

---

## 1. Lexical Rules & Literals

- **Semicolons are required** at the end of statements (`let`, assignments, expressions, `return`, `break`, `continue`, `import`, `const`, `extern fn`, struct fields).
- **Comments:** single-line `// ...` and block `/* ... */`.
- **Integer literals (`int`):** decimal (`42`, `1_000_000`), hex (`0xFF_00`), binary (`0b1010_0101`).
- **Machine `int` arithmetic** is wrapping signed 64-bit: `+`, `-`, `*`, unary `-` wrap modulo 2^64; `/` truncates toward zero, `MIN / -1 == MIN`, `MIN % -1 == 0`; division by zero is verified (`E0404`).
- **Float literals (`float`):** `3.14`, `1e-5`, `2.5e3`.
- **Character literals (`int`):** `'a'`, `'\n'`, `'\r'`, `'\t'`, `'\\'`, `'\''`, `'\0'` (evaluates to ASCII byte value as `int`).
- **Boolean literals (`bool`):** `true`, `false`.
- **Null literal (`null`):** compatible with `ptr`, `*T`, and `str`.
- **String literals (`str`):** `"hello\n"` (supports `\n`, `\r`, `\t`, `\\`, `\"`, `\0`). `str == str` compares string contents (`strcmp`); `str == null` and `str != null` compare pointers safely (use `str.equals(a, b)` for null-safe content equality).
- **Format strings (`str`):** `f"x={x}, sum={a + b}"` (use `{{` and `}}` for literal braces).

---

## 2. Types & Explicit Casts

### Primitive Types

| Type | Aliases | Representation | Notes |
| :--- | :--- | :--- | :--- |
| `int` | `i64` | Signed 64-bit integer | Default integer type |
| `u8` | `byte` | Unsigned 8-bit integer (0..255) | 1-byte stride in `*u8` and `u8[]` |
| `float` | `f64` | IEEE 754 64-bit float | Default floating-point type |
| `bool` | — | Boolean (`0` / `1`) | Required for conditions and contracts |
| `str` | — | C null-terminated `const char*` | `.len`, `+`, `f"..."` built in |
| `ptr` | — | Opaque C `void*` | Use `ptr` instead of `*void` |
| `void` | — | No return value | Functions only |
| `i32` | — | Signed 32-bit C `int` | **Valid only in `extern fn` signatures** |

### Compound Types

- **Raw pointers (`*T`):** e.g. `*int`, `*float`, `*u8`, `*str`, `*MyStruct`. Allocated with `new T[n]` (zero-initialized via `calloc`). Indexing `p[i]` uses 1-byte stride for `*u8` and 8-byte stride for all other types. No bounds checking on raw pointers.
- **Safe slices (`T[]`):** e.g. `int[]`, `float[]`, `u8[]`. Length-tracked heap buffers created with `[a, b, c]` or `make T[n]`.
  - `arr.len` → `int` (always `>= 0`)
  - `arr.ptr` → `*T` (direct pointer for C FFI)
  - `arr[i]` is bounds-checked (`0 <= i < arr.len`), proven statically when possible.
- **Function values (`fn(T1, T2) -> R`):** pointers to named QED functions usable in locals, parameters, returns, struct fields, and calls (`let p = even; p(7)`, `pick(true)(9)`). Functions with `own` parameters or `requires`/`ensures` contracts cannot be coerced into plain function values (`E0301`/`E0402`); wrong arity is `E0318`; `null` is rejected (`E0301`). Calls through function values are real indirect calls and conservatively invalidate memory facts in the prover.
- **Structs:** `new Struct { ... }` creates a heap pointer `*Struct` (alias on assignment); `Struct { ... }` / `mod.Struct { ... }` / `Generic<T> { ... }` creates an inline copyable value stored directly in locals, frames, arrays, and call arguments (copies are independent; nested value fields occupy their full size; recursive value fields are rejected). Value structs with owning fields are rejected with a dedicated diagnostic; keep those behind `*Struct`.
- **Enums:** strongly typed named integer variants (`enum Color { Red, Green = 5, Blue }`).

### Explicit Casts (`as`)

QED never implicitly widens or converts between numeric types (`int`, `u8`, `float`). Use `as`:

- Numeric ↔ numeric: `x as float`, `f as int`, `n as u8`, `b as int`
- `bool` → integer: `flag as int`, `flag as u8`
- `enum` ↔ `int`: `mode as int`, `1 as Mode`
- Pointer ↔ pointer / `ptr` / `str`: `s as *u8`, `buf as str`, `p as ptr`, `raw as *float`

---

## 3. Variables, Constants & Operators

```qed
const MAX_ITEMS: int = 1024;
const MASK = 0xFF;               // type inferred
const DOUBLE_MAX = MAX_ITEMS * 2; // compile-time arithmetic supported
```

Local variables are mutable and infer their type from the initializer:

```qed
let x = 10;                      // int
let y: float = 3.5;              // explicit annotation
let p: *int = null;              // required when initializing with null
```

### Operators (by precedence, highest to lowest)

1. Postfix: `f(...)`, `x.field`, `x.method(...)`, `a[i]`
2. Unary: `-x`, `!b`, `~bits`, `move x`
3. Cast: `expr as Type`
4. Multiplicative: `*`, `/`, `%`
5. Additive: `+`, `-` (`+` also concatenates `str + str`)
6. Shift: `<<`, `>>`
7. Bitwise AND: `&`
8. Bitwise XOR: `^`
9. Bitwise OR: `|`
10. Comparison: `<`, `<=`, `>`, `>=`
11. Equality: `==`, `!=`
12. Logical AND: `&&` (short-circuiting)
13. Logical OR: `||` (short-circuiting)

Compound assignments: `=`, `+=`, `-=`, `*=`, `/=`, `&=`, `|=`, `^=`, `<<=`, `>>=`.

Bitwise operators (`&`, `|`, `^`, `~`, `<<`, `>>`) require matching `int` or `u8` operands.

---

## 4. Control Flow & Loops

### `if` / `else if` / `else`

```qed
if x < 0 {
    println("negative");
} else if x == 0 {
    println("zero");
} else {
    println("positive");
}
```

### `match` (Exhaustive on Enums)

```qed
enum State { Idle, Running, Done }

match state {
    State.Idle => { println("idle"); }
    State.Running => { println("running"); }
    State.Done => { println("done"); }
}
```

- Missing an enum variant without a wildcard `_ => { ... }` arm is a compile error (`E0319`).
- `match` also works on `int`, `u8`, `bool`, and `str` (wildcard `_` recommended).
- **Data-carrying enums** (`std.option.Option<T> = None | Some(T)`, `std.result.Result<T,E> = Ok(T) | Err(E)`, or custom `enum E<T> { A(T), B }`): constructors infer the concrete type from the expected variable/return/call context (`let o: Option<int> = Option.Some(0)`); patterns `Option.Some(x)` bind a payload scoped to that arm; integer casts are forbidden (`E0314`). Ordinary `match` borrows the payload; `match move r` moves it out; a borrowed payload cannot escape/return past its owner (`E0406`).

### Loops

```qed
// 1. Half-open range loop [start, end) — auto-synthesizes `0 <= i` and `i < end` invariants!
for i in 0..arr.len {
    arr[i] = i * 2; // bounds proven statically even in --strict mode
}

// 2. Slice element iteration — auto-synthesizes bounds invariants!
for x in arr {
    total += x;
}

// 3. C-style for loop (parentheses required around header)
for (let i = 0; i < n; i += 1)
    invariant i >= 0 && i <= n
{
    total += i;
}

// 4. While loop
while i < n
    invariant i >= 0
{
    i += 1;
}
```

Both `break;` and `continue;` are supported (and run all active `defer` / RAII drops for exited scopes).

---

## 5. Functions, Entry Points & Built-ins

```qed
fn add(a: int, b: int) -> int {
    return a + b;
}

fn log_msg(msg: str) { // omitting `-> Type` means `-> void`
    println(msg);
}
```

- **Parameter limit:** up to 8 integer/pointer arguments and 8 float arguments per function.
- **Return checking:** every control-flow path of a non-`void` function must return a value (`E0305`).

### Entry Point (`main`)

Valid signatures for the entry module's `main`:

- `fn main()`
- `fn main() -> int`
- `fn main(argc: int, argv: *str) -> int`

### Built-in Functions

- `print(a, b, ...)` / `println(a, b, ...)` — prints any number of values (space-separated; `println` appends `\n`). Supports `int`, `u8`, `float`, `bool`, `str`, `ptr`, `*T`, `enum`.
- `assert(cond, "message");` — aborts with an error message if `cond` is false (used in runtime checks and `test` blocks).
- `prove(cond);` / `prove(cond, "message");` — compile-time formal proof obligation.
- `free(p);` — optional manual deallocation of a heap pointer, slice, or `*Struct` (statically verified against double-free and use-after-free). For a struct owner it recursively drops every `own` field with the same drop path as RAII, frees the owner once, and nulls the slot so branches/defer/auto-cleanup cannot double-free.

---

## 6. Structs, Methods (`impl`), Enums & Generics

### Structs & Methods

```qed
struct Vec2 {
    x: float;
    y: float;
}

impl Vec2 {
    fn len_sq(self) -> float {
        return self.x * self.x + self.y * self.y;
    }

    fn add(self, other: *Vec2) -> *Vec2 {
        return new Vec2 { x: self.x + other.x, y: self.y + other.y };
    }
}

let a = new Vec2 { x: 3.0, y: 4.0 };
let b = new Vec2 { x: 1.0, y: 2.0 };
let d = a.add(b).len_sq(); // method chaining works directly
```

- All fields must be specified in `new Struct { ... }`.
- Inside `impl`, `self` without a type annotation automatically has type `*StructName`.
- Use `own self` if a method consumes/takes ownership of the receiver.
- **Memory layout:** every ordinary struct field (`int`, `float`, `bool`, `u8`, `str`, `ptr`, `*T`, slices, enums) occupies an 8-byte slot; an inline value-struct field occupies its full recursively computed size (8-byte aligned). Heap `*Struct` layouts remain C-compatible; by-value aggregates are internal ABI only (`extern fn` rejects them). Value-struct calls use a hidden destination pointer and explicit frame copies — no heap allocation.

### Enums

```qed
enum HttpCode {
    Ok = 200,
    NotFound = 404,
    ServerError = 500,
}
```

Variants without explicit values auto-increment from `0` (or `prev + 1`).

### Compile-Time Generics (Monomorphized)

```qed
struct Pair<A, B> {
    first: A;
    second: B;
}

impl<A, B> Pair<A, B> {
    fn get_first(self) -> A {
        return self.first;
    }
}

fn pick_second<T>(a: T, b: T) -> T {
    return b;
}

let p = new Pair<int, float> { first: 7, second: 3.5 };
let v = pick_second<int>(10, 99);
```

- Type arguments are always explicit at instantiation (`Pair<int, float>`, `pick_second<int>(...)`, `vec.new_vec<int>()`).
- Generics are monomorphized at compile time with zero runtime overhead.

---

## 7. Strings & Format Strings

- `s.len` returns the byte length as `int` (`strlen`).
- `"hello " + name` allocates a concatenated `str` (auto-freed via RAII, or bump-allocated inside an active `arena`).
- `f"count={v.len}, ok={flag}, braces={{}}"` formats any combination of `int`, `u8`, `float`, `bool`, `str`, `ptr`, and `enum` expressions into a `str` (auto-freed via RAII or allocated in the active `arena`).
- Because `str` is a C `const char*`, it passes directly to C functions (`fopen`, `puts`, `strlen`) and casts to `*u8` for byte-level indexing.

---

## 8. Memory Management (Zero-GC RAII, `move`, `defer`, `arena`)

QED has **no garbage collector** and **no lifetime annotations (`'a`)**. Memory is managed deterministically at compile time.

### Lexical RAII (Auto-Drop)

Heap allocations (`[a, b]`, `make T[n]`, `new T[n]`, `new Struct { ... }`, `a + b`, `f"..."`) are automatically freed when their owning variable leaves scope — including on early `return`, `break`, `continue`, and before overwriting the variable with a new value:

```qed
fn work() -> int {
    let a = [1, 2, 3];
    if a[0] == 1 {
        return 42; // `a` is automatically freed here
    }
    a = [4, 5];    // old `[1, 2, 3]` is automatically freed before reassignment
    return a[0];   // `[4, 5]` is automatically freed here
}
```

### Borrowing, `own` & `move`

- **Parameters borrow by default:** passing `x` to `fn sum(arr: int[])` does **not** transfer ownership; the caller still owns and frees `x`.
- **`own` consumes:** `fn take(own buf: int[])` transfers ownership into `take`. Using `buf` in the caller afterward is a compile-time error (`E0406`).
- **`move x`:** explicitly transfers ownership between variables:
  ```qed
  let keep = new float[4];
  {
      let tmp = new float[4];
      keep = move tmp; // old `keep` freed; `tmp` moved out safely
  }
  ```
- **Returning an owned local:** `return buf;` automatically moves ownership to the caller (no drop inside the returning function).

### Struct Field Ownership (`own` vs Raw `*T`)

```qed
struct Holder {
    items: int[];     // OWNING slice (always owned)
    own raw: *float;  // OWNING pointer (marked with `own`)
    next: *Holder;    // RAW non-owning C pointer (views, linked lists, FFI)
}
```

- **`T[]` fields and `own field: *T` fields** are **owning**:
  1. Recursively freed automatically when the parent struct is dropped.
  2. Automatically freed whenever overwritten (`h.raw = new_ptr;`, with an `old != new` self-assignment guard).
- **Plain `field: *T` (without `own`)** is a **non-owning raw pointer** and is NOT freed when the struct drops.
- Storing an owned local into a struct field (`h.raw = tmp;`) moves ownership out of `tmp`. Storing a borrowed alias into an external struct field or outer variable is rejected at compile time (`E0406`).
- **Borrowed/static strings** passed to a consuming `own str` position are copied into an owned buffer before insertion (so string literals are never passed to `free`).

### `Vec<T>` Bounds & Ownership

- `new_vec<T>()` establishes `len == 0`; `get`/`set` require `0 <= idx < self.len`; `pop` requires `self.len > 0`.
- Verified effect summaries make `push` prove `len == old_len+1`, `pop` prove `len == old_len-1`, `clear` prove `len == 0`, and `set`/`get` preserve `len` across aliases (facts are invalidated by unknown calls, loop exits, and conflicting joins).
- `get` borrows an element (mutating/clearing/moving the container while the borrow is live is `E0406`), `pop` transfers ownership, `set` releases the displaced element, and `clear`/drop destroy exactly the live `0..len` range. `own data: *T` by itself only frees the backing buffer; growth moves elements without freeing them.

### Static Memory Safety Errors

| Error | Caught Condition |
| :--- | :--- |
| `E0406` | Use-after-free, use-after-move, reading a dangling alias after owner freed/moved/overwritten, escaping borrow into outer scope or return (`return a.ptr;`) |
| `E0407` | Double-free, freeing a borrowed alias, manually calling `free()` on an `arena` allocation |
| `E0408` | Returning an arena-allocated value or storing it into a variable declared outside the `arena` |

### `str` Ownership & Returning `str`

- String literals (`"hello"`) live in read-only memory and are never freed.
- Constructed strings (`f"..."`, `a + b`, `str.concat`, `str.slice`, `str.trim`, and user functions whose every return path returns a heap string / `buf as str`) are **heap-owned** and automatically freed via RAII (or bump-allocated in the active `arena`).
- Functions that mix static literals and heap buffers return an unowned `str` so callers never accidentally free static memory.
- In structs, `own text: str;` is an owning string field (auto-freed on drop and overwrite; storing a static string literal `"lit"` into an `own str` field is rejected with `E0406`). Plain `text: str;` is non-owning (for static literals or externally owned buffers).
- Storing `buf as str` into a struct field (`new Token { text: buf as str }`) or returning `return buf as str;` automatically transfers ownership of `buf` (no premature free on function exit).

### `defer`

Executes single statements (`defer fclose(f);`) or multi-statement blocks (`defer { cleanup(); log(); }`) in strict **LIFO** order on every exit path of the enclosing block (`return`, `break`, `continue`, or normal fallthrough). Return values of non-`void` calls in `defer` are safely ignored.

### `arena`

O(1) bump-pointer region allocator (64 KB auto-growing chunks). Arena scoping is **lexical**: allocations written directly inside `arena { ... }` (`make`, `new`, `new Struct`, `f"..."`, `a + b`) come from the arena and are freed in bulk on exit; helper functions called from inside an `arena` allocate on the regular heap (and are RAII-freed normally):

```qed
let total = 0;
arena scratch {
    let tmp = make int[4096];
    let msg = f"ready:{tmp.len}";
    total = tmp.len + msg.len;
} // entire arena freed in bulk here (zeroed first under --safe)
```

---

## 9. Formal Verification (`requires`, `ensures`, `invariant`, `prove`)

QED embeds a symbolic executor and exact rational linear-arithmetic + integer branch-and-bound solver.

### Contracts

```qed
fn clamp(x: int, lo: int, hi: int) -> int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    if x < lo { return lo; }
    if x > hi { return hi; }
    return x;
}
```

- `requires <bool>` — preconditions verified at every call site (`E0402`).
- `ensures <bool>` — postconditions verified on every `return` (`result` binds the return value, `E0401`).
- `invariant <bool>` — loop invariants checked on entry (base case) and preserved across loop body (inductive step, `E0403`).
- `prove(<bool>);` — inline compile-time assertion (`E0400`).

### Automatic Safety Obligations

Even without writing contracts, the prover automatically checks:
- **Division / modulo by zero (`E0404`):** `divisor != 0` on `/` and `%`.
- **Machine integer bounds:** fresh `int`s, call results, and slice lengths carry i64 range facts; linear arithmetic is only retained when the operation's result range is proven on the current path, otherwise contracts become `Unknown`/strict errors rather than false proofs. Use `requires x < 9223372036854775807` before `x + 1` when no path bound is available.
- **Slice bounds (`E0405`):** `0 <= i && i < arr.len` on `arr[i]`.
- **Non-negative allocation size (`E0405`):** `n >= 0` on `make T[n]` and `new T[n]`.
- **Null pointer dereference (`E0409`):** indexing or accessing fields on a statically known `null` pointer.

### `Hybrid` vs `--strict` Mode

- **Hybrid mode (default):**
  - `Proven` → zero runtime overhead.
  - `Disproven` (with concrete counterexample) → **compile error**.
  - `Unknown` (e.g. nonlinear math, floats, unannotated loops) → emits a fast runtime check.
- **Strict mode (`--strict`):** every obligation must be `Proven` statically; any `Unknown` obligation fails compilation with an explanation.

### Tips for `--strict` Proofs

- Prefer `for i in 0..arr.len`, `for x in arr`, `for x in vec` (canonical `std.vec.Vec<T>`), and `for b in "UTF-8"` (bytes as `u8` up to the first NUL) — QED evaluates the source and length once, injects loop bounds invariants (preserving `arr.len` across element writes), and rejects mutating/moving/freeing a live Vec source via alias or mutating call with `E0410`.
- Constant-divisor integer division (`x / 2`), modulo (`x % 4`), and right-shifts (`x >> 1`) on non-negative expressions (`x >= 0`) are modeled as exact linear bounds — textbook binary search (`lo + (hi - lo) / 2`) proves directly in `--strict`.
- `ensures result.len == arr.len + 1` works on slice-returning functions and propagates to callers (`let ps = prefix_sums(data);`).
- `assert(cond, "msg");` injects `cond` into subsequent path facts for the prover.
- Struct fields (`self.cap`) are unconstrained across method boundaries (no struct invariants yet); read into a local (`let cap = self.cap; if cap > 0 { ... }`) to refine with branch guards.
- For manual `while` / `for` loops, any variable modified inside the loop loses its prior facts unless you state them in `invariant` clauses (`invariant` preservation is checked on both loop fallthrough and `continue;`).
- You can attach contracts to `extern fn` declarations (e.g. `extern fn strlen(s: str) -> int ensures result >= 0;`) so the prover knows their postconditions.
- Note: `qedc verify file.qed` only verifies generic `struct`/`impl`/`fn` templates once instantiated from a caller or `test` block.

---

## 10. Modules, Imports & `qed.toml` Projects

### Import Syntax

All of the following forms are supported (both `/` and `.` separators work identically):

```qed
import std/vec;                     // namespace import -> vec.new_vec<int>()
import std.str as s;                // aliased namespace -> s.contains(...)
import std/math { clamp_i, PI };    // selective direct import -> clamp_i(...), PI
import std.vec { Vec, new_vec };    // works with generic structs & functions too
import std/math as m { PI };        // both alias AND selective symbols
import math as m;                   // bare single-segment std fallback -> std/math.qed
import math { clamp_i };            // selective short std import
import "relative/helper.qed";       // explicit file path
import mydep;                       // package from qed.toml [dependencies]
import mydep.submod { helper };     // submodule inside a dependency
```

Importing a non-existent symbol in `{ ... }` fails with `E0253`.

### Resolution Order

For `import a/b;` (or `import a.b;`):
1. `std/...` → standard library (`QED_STD_PATH` env var → `./std/` → near `qedc` executable → compiler source dir).
2. `a` matches a key in `qed.toml` `[dependencies]` → `<dep_root>/src/b.qed` or `<dep_root>/b.qed` (or `[package].entry` / `src/lib.qed` when no submodule is given).
3. Relative to the importing file's directory (`<current_dir>/a/b.qed`).
4. Relative to the owning dependency's `src/` (when inside a dependency).
5. Relative to `<project_root>/src/a/b.qed` or `<project_root>/a/b.qed`.
6. Bare single-segment names only (`import math;`): last-resort standard-library lookup `std/math.qed` via the same `QED_STD_PATH` / `std/` search. Local files and project modules win over this fallback; explicit `import std.math;` still selects the standard module. String-path imports (`import "math.qed";`) and multi-segment paths (`company.math`) never use this fallback. Equivalent spellings of the same canonical file load it once.

### `qed.toml` Manifest

```toml
[package]
name = "myapp"
version = "0.1.0"
entry = "src/main.qed"   # default: src/main.qed (libs use src/lib.qed)

[build]
strict = false           # default: false
safe = false             # default: false
# target = "x86_64-linux"
c_files = ["c_src/helper.c"]
libs = ["m"]             # passed as -lm (or raw -L... / -Wl,... flags)
frameworks = []          # macOS only: passed as -framework <Name>

[dependencies]
utils = { path = "../utils" }
json = { git = "https://github.com/user/qed-json.git", rev = "main" }
# `branch = "..."` and `tag = "..."` are also accepted for git deps
```

- Git dependencies are cloned into `.qed/deps/<name>` and pinned in `qed.lock`.
- If a dependency has its own `qed.toml` with `c_files`, `libs`, or `frameworks`, they are automatically linked into your binary.
- When you omit `<file.qed>` in `qedc build/run/test/verify/asm`, `qedc` walks upward from the current directory to find `qed.toml`.
- `qedc build` without `-o` writes `build/<name>` (or `build/<name>.exe` for `x86_64-windows`).

---

## 11. C Interoperability (FFI)

Declare C functions with `extern fn` (or `extern "actual_c_symbol" fn qed_name`):

```qed
// QED side
struct CryptoCtx {
    rounds: int;     // C: int64_t
    weight: float;   // C: double
    own buf: *u8;    // C: uint8_t*
}

extern fn crypto_score(ctx: *CryptoCtx, n: i32) -> i32;
extern "exit" fn c_exit(code: i32);
```

- Every QED struct field (`int`, `float`, `bool`, `u8`, `str`, `ptr`, `*T`) occupies an **8-byte slot** in declaration order (`int64_t`, `double`, pointers in C). Do not mirror QED slices (`T[]`) directly in C structs — pass `slice.ptr` and `slice.len` instead.
- `i32` converts automatically to/from QED `int` (including proper sign extension on return).
- Link `.c` files and libraries on the CLI (`qedc run main.qed helper.c -lm -framework Foundation`) or permanently via `[build]` in `qed.toml`. Under `--safe`, linked `.c` files are compiled with `-fvisibility=hidden` and stripped.

---

## 12. Standard Library (`std/`)

| Module | Exact Signatures & Constants |
| :--- | :--- |
| **`std/math`** | Constants `PI`, `TAU`, `E`, `SQRT2`, `MAX_INT`, `MIN_INT`, `MAX_FLOAT`. From libm: `sqrt`, `cbrt`, `hypot(x, y)`, `pow(x, y)`, `exp`, `exp2`, `expm1`, `log`, `log2`, `log10`, `log1p`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2(y, x)`, `sinh`, `cosh`, `tanh`, `fabs`, `floor`, `ceil`, `trunc`, `round`, `fmod(x, y)`, `copysign(x, sign)`. Floats: `min_f`, `max_f`, `clamp_f(x, lo, hi)`, `sign_f`, `lerp(a, b, t)`, `is_nan`, `is_inf`, `is_finite`, `radians`, `degrees`. Integers: `abs_i`, `min_i`, `max_i`, `clamp_i(x, lo, hi)`, `sign_i`, `floor_div(a, b)` and `floor_mod(a, b)` *(round down, `b > 0`)*, `sqrt_i(n)`, `gcd(a, b)`, `lcm(a, b)`, `pow_i(base, exponent)`. `lcm` and `pow_i` stop the program on overflow. |
| **`std/option`** | `enum Option<T> { None, Some(T) }` |
| **`std/result`** | `enum Result<T, E> { Ok(T), Err(E) }` |
| **`std/bytes`** | [Binary data](#binary-data) on `u8[]` with `from_str`, `to_str`, `from_hex`, `to_hex`, `slice`, `concat`, `equals`, `read_file` and `write_file`. |
| **`std/map`** | [Hash maps](#hash-maps) `Map<K, V>` in insertion order: `new_map<K, V>()`, `map_with_capacity<K, V>(n)`, `insert`, `get`, `get_or`, `at`, `contains`, `remove`, `remove_at`, `find`, `entry`, `first`, `next`, `key_at`, `value_at`, `set_at`, `len`, `is_empty`, `clear`, and `add<K>`, `keys<K, V>`, `values<K, V>`. |
| **`std/set`** | `Set<T>` in insertion order, backed by `Map<T, bool>`: `new_set<T>()`, `set_with_capacity<T>(n)`, `insert(own k) -> bool`, `contains(k)`, `remove(k) -> bool`, `len`, `is_empty()`, `clear()`, `first()`, `next(i)`, `item_at(i)`, `remove_at(i)` *(borrowed)*, `items<T>(s) -> *Vec<T>` *(copies)*. |
| **`std/str`** | [Text functions](#text) on UTF-8 bytes: `len`, `is_empty`, `equals`, `compare`, `byte_at`, `starts_with`, `ends_with`, `contains`, `count`, `find`, `find_from`, `rfind`, `slice`, `concat`, `repeat`, `replace`, `trim`, `trim_start`, `trim_end`, `upper`, `lower`, `split`, `lines`, `words`, `join`, `join_slice`, `to_int`, `to_float`, `parse_int`, `parse_float` |
| **`std/strbuf`** | `StrBuf`, `new_strbuf()`, `strbuf_with_capacity(bytes)` build text in linear time: `append(s)`, `append_byte(b)`, `append_int(n)`, `append_float(x)` *(shortest exact text)*, `append_bytes(u8[])`, `append_slice(s, start, end)` *(clamped like `str.slice`)*, `slice(start, end) -> str` *(clamped copy)*, `find(needle, from) -> int` *(or `-1`)*, `len`, `is_empty()`, `reserve(extra)`, `truncate(n)`, `clear()`, `to_str()` *(copy)*, `finish() -> str` *(takes the builder, copies nothing)*. Prefer it to `s = s + piece` in a loop. |
| **`std/sort`** | `sort<T>(items: T[])` for `int`, `float` and `u8` *(linear time, `NaN` last)*, `sort_by<T>(items, compare: fn(T, T) -> int)` *(stable, O(n log n) at worst)*, `reverse<T>`, `is_sorted<T>`, `min<T>`, `max<T>` *(skip `NaN`)*, `lower_bound<T>(sorted, x)`, `binary_search<T>(sorted, x)` *(first match or `-1`)*. For a `Vec`: `sort_vec<T>`, `sort_vec_by<T>`, `sort_strings(*Vec<str>)`, `lower_bound_vec<T>`, `binary_search_vec<T>`, `min_vec<T>`, `max_vec<T>`. The comparator returns a negative, zero or positive `int`. Value structs do not fit function values, so sort `*T` elements. Sorting allocates a buffer of the same length. |
| **`std/fmt`** | `number(x: float)` *(shortest text that reads back to the same value: `0.1`, `1e+300`)*, `fixed(x, decimals)` *(correctly rounded)*, `hex(n)`, `binary(n)` *(64-bit pattern)*, `thousands(n)`, `zero_pad(n, width)`, `pad_left(s, width, fill)`, `pad_right(s, width, fill)`. Widths count characters, `fill` is a byte such as `' '`. All return owned strings. |
| **`std/path`** | `join(base, child)`, `basename(p)`, `dirname(p)`, `ext(p)` return owned strings. `is_absolute(p)` returns a boolean. |
| **`std/time`** | `unix()`, `unix_ms()`, `monotonic_ms()`, `sleep_ms(ms)`, `iso_utc(seconds)`. |
| **`std/random`** | `range(start, end)`, `unit()`, `choice<T>(items)`. |
| **`std/fs`** | [Directory operations and copying](#files-paths-time-and-random-selection), `exists(path: str) -> bool`, `read_file(path: str) -> str` *(owned, `""` on error)*, `try_read_file(path: str) -> Result<str, IoError>`, `write_file(path: str, content: str) -> bool`, `append_file(path: str, content: str) -> bool`, `try_write_file` and `try_append_file` `-> Result<int, WriteError>` *(bytes written, or `NotFound`, `Denied`, `NoSpace`, `Failed`)*, plus C wrappers: `fopen(path: str, mode: str) -> ptr`, `fclose(file: ptr) -> i32`, `fseek(file: ptr, offset: int, whence: i32) -> i32`, `ftell(file: ptr) -> int`, `fread(buf: ptr, size: int, count: int, file: ptr) -> int`, `fwrite(buf: ptr, size: int, count: int, file: ptr) -> int`. The read functions accept pipes and devices such as `/dev/stdin`. |
| **`std/os`** | [Programs and environment](#programs-and-environment): `args() -> *Vec<str>`, `env(name: str) -> Option<str>`, `getenv_or(name: str, fallback: str) -> str` *(borrowed)*, `set_env(name: str, value: str) -> bool`, `unset_env(name: str) -> bool`, `cwd() -> str`, `set_cwd(path: str) -> bool`, `run(command: str[]) -> Result<*Output, RunError>`, `run_vec(command: *Vec<str>, input: str) -> Result<*Output, RunError>`, `exit(code: int)`, `unix_time() -> int` |
| **`std/io`** | [Streams](#streams): `next_line() -> Option<str>`, `read_all() -> str`, `read_all_bytes() -> u8[]`, `read_line(max_len: int) -> str`, `write(s)`, `write_byte(b: u8)`, `flush() -> bool`, `eprint(s)`, `eprintln(s)`, `Reader` from `open(path)`, `Writer` from `stdout()`, `create(path)` and `append(path)`. |
| **`std/url`** | `encode(s: str) -> str` (component encoding, uppercase `%HH` over UTF-8 bytes, unreserved `A-Za-z0-9-._~`), `decode(s: str) -> Result<str, DecodeError>` (strict percent/UTF-8/NUL/NUL-free checks, `+` stays plus), `param(base: str, name: str, value: str) -> str` (appends `name=value` before `#`, respecting existing `?`/`&`) |
| **`std/utf8`** | internal shared validator: `is_valid(p: *u8, n: int) -> bool` (strict RFC 3629 UTF-8 validation) |
| **`std/json`** | [Reading and writing JSON](#json): `parse(text: str) -> *Document`, getters by JSON Pointer path or by node, `quote(text: str) -> str`, and `new_writer() -> *Writer`. |
| **`std/net`** | [Binary HTTP and file transfers](#binary-http) plus text requests with `Response { status: int; own body: str; error: str; own headers: str; }` with `ok() -> bool` and `header(name: str) -> str` (case-insensitive, last value trimmed, missing => empty owned string); `get(url: str) -> *Response`, `post_json(url: str, body: str) -> *Response` (10 s timeout, `Content-Type: application/json`), `request(method: str, url: str, headers: str[], body: str, timeout_ms: int) -> *Response`. Methods: `GET`, `HEAD`, `POST`, `PUT`, `PATCH`, `DELETE`; HTTP/HTTPS only; no redirect following; 4 MiB in-memory response and 64 KiB header limits; stable error strings `invalid_argument`, `invalid_url`, `invalid_header`, `timeout`, `tls`, `too_large`, `invalid_text`, `network`. `invalid_url` covers malformed schemes/hosts/brackets and invalid ports (including libcurl `CURLE_URL_MALFORMAT`); TLS error classification uses named libcurl `CURLE_SSL*`/`CURLE_PEER_FAILED_VERIFICATION` constants. Uses the system libcurl through a small built-in C adapter; programs resolving the canonical `std/net` are linked with `-lcurl` automatically (no manual C file/flag). `QED_NET_CA_FILE` optionally selects a local CA file for TLS; certificate and hostname verification stay enabled. |
| **`std/vec`** | `struct Vec<T> { own data: *T; len: int; cap: int; }`, `new_vec<T>()`, `with_capacity<T>(n)`, `from_slice<T>(items: T[])` *(copies strings)*, `extend_slice<T>(v, items)`, `index_of<T>(v, x) -> int`, `contains<T>(v, x) -> bool`. Methods: `push(own x)`, `get(i)`, `set(i, own x)`, `first()`, `last()`, `pop()`, `insert(i, own x)`, `remove(i)` *(keeps the order)*, `swap_remove(i)` *(O(1))*, `swap(i, j)`, `reverse()`, `extend(own other: *Vec<T>)`, `reserve(extra)`, `truncate(n)`, `is_empty()`, `clear()` |

Note: on Linux/Windows when calling `libm` float functions from `std/math` (`sqrt`, `sin`, etc.), pass `-lm` or add `libs = ["m"]` in `qed.toml`.

**libcurl dependency for `std/net`:** linking a program that resolves the standard `std/net` module requires system libcurl development headers (`curl/curl.h`) and library (`-lcurl`): supplied by the macOS SDK/Xcode Command Line Tools on macOS, `libcurl4-openssl-dev` / `libcurl-devel` on Linux, and the matching MinGW-w64 libcurl package on Windows. `qedc verify`/`qedc asm` and programs that do not use `std/net` never require libcurl. Missing headers/library produce `E0502` with a platform hint. DNS resolution and TLS trust use the platform libcurl backend; certificate and hostname verification are always enabled (no insecure/downgrade switch, no localhost exception). `QED_NET_CA_FILE` may point at an explicit CA file via `CURLOPT_CAINFO`; an explicitly set but unreadable file reports `tls`. The system trust store is never modified. DNS behavior/timeouts follow the linked libcurl build and system resolver.

### Text

`std/str` works on byte offsets. Case and whitespace rules cover ASCII and leave other UTF-8 bytes unchanged. Every returned string is an owned copy.

- `find`, `find_from(s, needle, from)` and `rfind` return an offset or `-1`. `compare(a, b)` returns `-1`, `0` or `1` in byte order.
- `slice(s, start, end)` clamps its offsets, and a `start` past the end gives `""`. A `str` has no stored length, so `slice` and `find_from` read the text from its beginning up to the offset. In a loop over a large text use `split`, `lines` or `words`, or load the text into a `StrBuf`: its `slice(start, end)` and `find(needle, from)` know the length and go straight to the offset.
- `split(s, sep)` keeps empty pieces, and an empty `sep` gives the whole text. `lines(s)` drops `\n` and `\r\n` and adds no empty line after a final line break. `words(s)` splits at runs of whitespace. All three return `*Vec<str>`.
- `join(parts, sep)` takes a `*Vec<str>`, `join_slice(parts, sep)` takes a `str[]`.
- `parse_int` and `parse_float` accept a whole decimal number or return `ParseError.Empty`, `Invalid` or `Overflow`. `to_int` and `to_float` stop at the first unexpected byte, like C.

### Hash maps

Keys can be `int`, `u8`, `bool`, `str` and ordinary enums. Float and data-enum keys are rejected (`E0301`). String keys are compared by content.

```qed
import std.map as map;
import std.map { Map, new_map };

let counts = new_map<str, int>();
for w in words { map.add<str>(counts, w, 1); }

for (let i = counts.first(); i >= 0; i = counts.next(i)) {
    println(counts.key_at(i), counts.value_at(i));
}
```

- `insert(own k, own v)` returns `true` for a new key. `entry(k, own v)` returns the position of `k` and adds `v` first when the key is missing.
- `get(k) -> Option<V>` and `get_or(k, fallback)` copy the value. A `*T` or `T[]` value and an enum that holds one or a `str` have one owner and cannot be copied, so both calls are `E0406` on such a map.
- `at(k)`, `key_at(i)` and `value_at(i)` borrow from the map. `at` stops the program when the key is missing. `set_at(i, own v)` replaces a value.
- `find(k)`, `first()` and `next(i)` return a position or `-1`. Iteration follows insertion order. `remove_at(i)` removes the entry at a position, also inside the loop, and `m.remove_at(m.first())` drops the oldest entry in constant time. An insert may move entries, so take new positions after it.
- Lookups, inserts and removals take constant time on average. Removed entries are reclaimed without growing the table. The hash has no secret seed, so do not index untrusted input that can be chosen to collide.

### JSON

`json.parse(text)` returns a `*Document` with its own copy of the text. It accepts strict RFC 8259 text of any size in UTF-8, with at most 64 open containers. When the text is not valid, `ok()` is `false`, `error` is `invalid_json`, `invalid_utf8`, `duplicate_key`, `too_deep` or `too_large` (4 GiB), and every getter returns its fallback.

```qed
import std.json;

let doc = json.parse(text);
let first_name = doc.text("/users/0/name", "?");

let users = doc.member(doc.root, "users");
for (let u = doc.first(users); u >= 0; u = doc.next(u)) {
    total += doc.number_at(doc.member(u, "score"), 0.0);
}

let w = json.new_writer();
w.begin_object();
w.key("total");
w.number(total);
w.end_object();
println(w.to_str());
```

- Path getters: `has(path)`, `is_null(path)`, `length(path) -> int` (`-1` for scalars), `text`, `integer`, `number` and `boolean` with `(path, fallback)`. Paths follow RFC 6901: `""` is the root, `~1` is `/` and `~0` is `~`. A loop over `f"/{i}/name"` with growing `i` takes one step per item, also as an inner loop such as `f"/{y}/{x}"`.
- A node is an `int` that names one value of the document. `-1` means missing, and every method accepts it. `root`, `find(path)`, `member(node, name)`, `item(node, index)`, `first(node)` and `next(node)` return nodes. `count(node)` is the number of children or `-1`.
- Node getters: `text_at`, `integer_at`, `number_at` and `boolean_at` with `(node, fallback)`, `is_null_at(node)`, `key(node)`, `is_object`, `is_array`, `is_text`, `is_number` and `is_boolean`. `key_is(node, name)` and `text_is(node, text)` compare without building a string.
- `text`, `text_at` and `key` return owned strings. `integer` accepts whole numbers that fit in `int`. `number` returns the nearest `float`, and the fallback when the value is too large. `\u0000` is refused, because `str` cannot hold it.
- A `Writer` has `begin_object`, `end_object`, `begin_array`, `end_array`, `key(name)`, `text(s)`, `integer(n)`, `number(x)`, `boolean(b)`, `null_value()`, `raw(json)` and `to_str()`. It places the commas and escapes strings. Infinity and NaN become `null`. Closing what was opened is up to you.
- `quote(text)` returns one string in quotes.

### Streams

`std/io` shares the buffers of C stdio, so it mixes with `println` and C code. Lines may have any length and come without `\n` or `\r\n`.

```qed
import std.io;
import std.option { Option };

while true {
    match io.next_line() {
        Option.Some(line) => { println(line.len); }
        Option.None => { break; } // end of the input
    }
}

let made = io.create("table.txt");
match move made {
    Result.Ok(out) => {
        for i in 0..1000 { out.write_int(i); out.write("\n"); }
        if !out.close() { io.eprintln("cannot write table.txt"); }
    }
    Result.Err(e) => { io.eprintln("cannot create table.txt"); }
}
```

- `next_line()` returns `None` at the end of the input. `read_line(max_len)` cuts longer lines and returns an empty string at the end.
- A `Writer` has `write`, `write_line`, `write_byte`, `write_int`, `write_float`, `write_bytes`, `flush() -> bool` and `close() -> bool`. It collects 64 KiB before writing, so call `flush` or `close` at the end. Both return `false` when anything since the start failed to arrive.
- `io.open(path) -> Result<*Reader, IoError>` reads a file with `next_line()` and `close()`.
- A string from `read_all` or `fs.read_file` ends at the first NUL byte. Use `read_all_bytes` or `bytes.read_file` for binary data.

### Binary HTTP

`import net;` links system libcurl with its MIME API. Binary requests preserve every byte including zeros. Text requests still reject embedded zeros and invalid UTF-8.

| Call | Behavior |
| --- | --- |
| `net.get_bytes(url)` | GET with a 10 s timeout. |
| `net.post_bytes(url, data, content_type)` | POST a borrowed `u8[]` with an explicit media type such as `"application/octet-stream"`. Timeout is 10 s. |
| `net.request_bytes(method, url, headers, data, timeout_ms)` | Same methods and header checks as `net.request`. Pass a `str[]` of headers and a `u8[]` body. GET and HEAD require an empty body. Timeout is 1–60,000 ms. |
| `net.upload_file(url, field, path)` | POST one file as `multipart/form-data`. The field is an HTTP token, the filename is the basename and the part type is `application/octet-stream`. The file is streamed with a 60 s timeout. |
| `net.download(url, path)` | Stream GET to a sibling temporary file with a 60 s timeout. A completed 2xx response, including an empty one, atomically replaces the destination. The parent directory must exist. Returns `*Response` with an empty body. |

The first four calls return `*net.ByteResponse` with an owned `body: u8[]` up to 4 MiB. Both response types expose `status`, `error`, `headers`, `ok()` and `header(name)`. A download to disk has no 4 MiB limit. HTTP errors retain the status code. A transport or local failure gives status zero and a nonempty error, including `"file"` for file failures. Paths and media types must be nonempty and contain no control bytes. Redirects are returned to the caller.

```qed
import net;

fn upload(endpoint: str, filename: str) -> bool {
    let response = net.upload_file(endpoint, "file", filename);
    return response.ok();
}
```

### Files, paths, time and random selection

- `fs.is_file(p)` and `fs.is_dir(p)` check the entry type. `fs.mkdir(p)` creates one directory and accepts an existing directory. `fs.remove_file(p)` removes a file or link. `fs.remove_dir(p)` removes only an empty directory. `fs.copy_file(src, dst)` preserves binary contents and refuses an existing destination. Each returns `bool`. `fs.rename(from, to)` moves a file or directory and replaces an existing file.
- `fs.list_dir(p)` returns `Result<*Vec<str>, fs.IoError>` with owned names in filesystem order, excluding `.` and `..`. An empty directory succeeds. Errors are `NotFound` and `ReadError`. Use `for name in entries` in the `Result.Ok` branch.
- `path` works on strings, accepts both slash styles and preserves roots including `C:/`. Trailing separators are ignored when extracting a component. An absolute child replaces the base in `path.join`, which inserts `/` when needed. No filesystem access or resolution of `..` occurs. `path.dirname("name")` is empty. `path.ext("a.tar.gz")` is `".gz"`. Both `.env` and `file.` have empty extensions.
- `time.unix()` and `time.unix_ms()` give seconds and milliseconds since the Unix epoch. Use differences of `time.monotonic_ms()` for durations. `time.sleep_ms(ms)` returns `false` on failure or outside 0–86,400,000 ms. `time.iso_utc(seconds)` produces an owned UTC string such as `1970-01-01T00:00:00Z`, or an empty string outside 1970–9999.
- `random.range(start, end)` requires `start < end` and excludes `end`. `random.unit()` returns a float in `[0, 1)`. For a nonempty slice, call `random.choice<int>(numbers)` or `random.choice<str>(names)`. Keep the owner alive when borrowing a string or pointer. These helpers are for simulation and selection.

### Programs and environment

```qed
import std.os;
import std.result { Result };

match os.run(["git", "status", "--short"]) {
    Result.Ok(done) => { println(done.status, done.out); }
    Result.Err(e) => { println("git cannot be started"); }
}
```

- `os.run(command)` starts the program named by the first string with the others as its arguments, waits for it and returns an `Output` with `status`, `out`, `err` and `ok()`. There is no shell, so spaces and quotes in arguments need no care. Use `["sh", "-c", text]` when you want one. `os.run_vec(command, input)` takes a `*Vec<str>` and passes `input` to the program's stdin, which is empty otherwise.
- `status` is the exit code, or 128 plus the signal number when a signal ended the program. `ok()` means 0. A failed start gives `NotFound`, `Denied` or `Failed`. `out` and `err` end at the first NUL byte. On Windows `.bat` and `.cmd` files give `Denied`, because `cmd.exe` would read the arguments as commands.
- `os.args()` returns the arguments without the program name. `os.env(name)` copies a variable. `os.getenv_or(name, fallback)` borrows it, so do not keep the result after `set_env`.

### Binary data

`import bytes;` and `import std.bytes;` expose the same functions on ordinary `u8[]` buffers. All functions borrow their inputs. Each returned buffer or string owns its storage. Use `match` to inspect a result or `match move` to take ownership of its contents.

```qed
import bytes;
import result { Result };

fn main() -> int {
    let input = bytes.read_file("input.bin");
    match input {
        Result.Ok(data) => {
            let hex = bytes.to_hex(data);
            println(data.len, hex);
            if !bytes.write_file("copy.bin", data) { return 2; }
        }
        Result.Err(e) => { return 1; }
    }
    return 0;
}
```

| Call | Result |
| --- | --- |
| `bytes.from_str(s)` | A copy of the UTF-8 bytes in `s`, excluding the terminating zero. |
| `bytes.to_str(data)` | `Result<str, BytesError>`. A zero anywhere gives `Nul`. Otherwise malformed UTF-8 gives `InvalidUtf8`. |
| `bytes.to_hex(data)` | A lowercase string with two hex digits per byte, including leading zeros. |
| `bytes.from_hex(s)` | `Result<u8[], BytesError>`. Accepts pairs of hex digits in either case. An odd digit count, whitespace, a `0x` prefix or a non-hex digit gives `InvalidHex`. |
| `bytes.slice(data, start, end)` | A copy of the bytes from `start` up to but excluding `end`. Requires `0 <= start <= end <= data.len`. |
| `bytes.concat(a, b)` | A new buffer containing all bytes of `a` followed by all bytes of `b`. |
| `bytes.equals(a, b)` | `true` if the lengths and all bytes match. |
| `bytes.read_file(path)` | `Result<u8[], BytesError>`. Reads a file, pipe or device to its end in binary mode. Errors are `OpenFailed` or `ReadFailed`. |
| `bytes.write_file(path, data)` | Creates or truncates the file in binary mode and returns `true` on success. A failed write can leave a partial file. |

Empty buffers, empty strings and empty files are valid. Use `data.len` for the byte count, including any zeros.
The verifier tracks `end - start` as the length of a slice and `a.len + b.len` as the length of a concatenation.

---

## 13. Built-in Tests (`test`)

Write tests directly in any `.qed` file alongside your code:

```qed
test "clamp bounds" {
    assert(clamp(150, 0, 100) == 100, "upper clamp");
    assert(clamp(-5, 0, 100) == 0, "lower clamp");
}
```

Run with `qedc test [file.qed] [--strict] [--safe]`. Test files do not require a `main` function; `qedc test` generates a native test runner binary that executes every `test` block across all loaded modules and exits non-zero on failure.

---

## 14. CLI, Targets, Optimizer & `--safe` Hardening

### Commands

| Command | Description |
| :--- | :--- |
| `qedc new <name> [--lib]` | Create a new project directory with `qed.toml` and starter code |
| `qedc init [--lib]` | Initialize `qed.toml` in the current directory |
| `qedc run [file.qed] ... [-- <args...>]` | Verify, compile to a temp binary, execute with optional program args |
| `qedc build [file.qed] ... [-o <out>]` | Verify, compile, and link a native binary (`build/<name>` in projects) |
| `qedc test [file.qed] ...` | Verify and run all `test "..."` blocks |
| `qedc verify [file.qed] [--strict] [--json]` | Run type checker, formal prover, and memory analyzer without linking |
| `qedc asm [file.qed] [--target <t>]` | Print generated native assembly to stdout |
| `qedc spec` | Print compact LLM reference specification |

### Flags

- `--strict` — require 100% static proofs (no runtime fallback checks).
- `--json` — output structured JSON diagnostics / verification report.
- `--target <t>` — `arm64-macos` (`arm64`, `macos`), `x86_64-linux` (`x64`, `linux`), `x86_64-windows` (`win64`, `windows`, `x64-windows`).
- `--no-opt` — disable the optimization pipeline (constant folding, DCE, copy propagation, inlining, TCO, register allocation, loop rotation, peephole).
- `--safe` — enable binary hardening: Control Flow Flattening + decoy blocks, 64-bit opaque predicates, MBA/XOR constant encoding, rolling-XOR runtime string encryption, internal symbol hiding + linker strip, stack frame zeroing on return, and heap zeroing before `free`.
- `--safe-seed <u64>` — deterministic PRNG seed for `--safe` builds (implies `--safe`).
- `--emit-asm <file.s>` — save generated assembly alongside `qedc build`.
- `-o <path>` — output binary path.
- `-l<lib>`, `-L<dir>`, `-Wl,<arg>`, `-framework <Name>` — linker flags.

---

## 15. Error Codes Reference

| Range | Category | Key Codes |
| :--- | :--- | :--- |
| `E01xx` | Lexer | Invalid token, unterminated string/comment, bad numeric literal |
| `E02xx` | Parser, Imports & Packages | `E0200`–`E0228` syntax errors; `E0250` module not found; `E0252` duplicate import alias/symbol; `E0253` missing selectively imported symbol; `E0260`–`E0263` `qed.toml` / dependency / scaffold errors |
| `E03xx` | Type Checker & Sema | `E0300` duplicate declaration; `E0301` type mismatch; `E0303` invalid `main` signature; `E0304` missing `main`; `E0305` missing return; `E0307` unknown type/module; `E0309` undefined var/const; `E0314` invalid cast; `E0319` non-exhaustive enum `match`; `E0320` non-constant `const`; `E0322` generic instantiation error |
| `E04xx` | Formal Prover & Memory | `E0400` `prove` failed; `E0401` `ensures` failed; `E0402` `requires` failed; `E0403` `invariant` failed; `E0404` division/modulo by zero; `E0405` slice out-of-bounds or negative alloc length; `E0406` use-after-free / use-after-move / escaping borrow / dangling alias; `E0407` double-free / alias-free / arena-free; `E0408` arena pointer escape; `E0409` null pointer dereference |
| `E05xx` | Assembler & Linker | C compiler/linker failure (`clang` / `cc` / `gcc`) |
