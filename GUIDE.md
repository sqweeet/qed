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
- **Names:** letters, digits and `_`, not starting with a digit. The compiler keeps `__qed_...`, `__impl_...`, `__Tuple2` (any number) and `__m0`, `__m0_...` (any number) for itself; writing one is `E0234`. Other names may begin with `__`.
- **Comments:** single-line `// ...` and block `/* ... */`.
- **Integer literals (`int`):** decimal (`42`, `1_000_000`), hex (`0xFF_00`), binary (`0b1010_0101`).
- **Machine `int` arithmetic** is wrapping signed 64-bit: `+`, `-`, `*`, unary `-` wrap modulo 2^64; `/` truncates toward zero, `MIN / -1 == MIN`, `MIN % -1 == 0`; division by zero is verified (`E0404`).
- **Float literals (`float`):** `3.14`, `1e-5`, `2.5e3`.
- **Character literals (`int`):** `'a'`, `'\n'`, `'\r'`, `'\t'`, `'\\'`, `'\''`, `'\0'` (evaluates to ASCII byte value as `int`).
- **Boolean literals (`bool`):** `true`, `false`.
- **Null literal (`null`):** compatible with `ptr`, `*T`, and `str`.
- **String literals (`str`):** `"hello\n"` (supports `\n`, `\r`, `\t`, `\\`, `\"`, `\0`). `str == str` compares string contents; `str == null` and `str != null` compare the pointer.
- **Text blocks:** `"""` starts and ends a string with several lines, `f"""` one with values inside. The line breaks next to the quotes and the indentation that all lines share are not part of the text. A single `"` needs no backslash:

  ```qed
  let page = f"""
      <a href="{link}">
        {title}
      </a>
      """;     // `<a href=...>\n  Home\n</a>`
  ```
- **Structs, enums and slices are equal by content:** `pen == Pen { width: 1 }`, `find(1) == Ok(1)`, `found != None`, `list == [1, 2]`. A method `fn equals(self, other: T) -> bool` of the type replaces the comparison. Two pointers, also `*Vec` and `*Map`, are equal if they lead to the same object; compare the elements of vectors with `v[..] == w[..]`.
- **A null string is an empty text:** its `len` is 0, `null == ""` holds for two `str` values, it prints and joins as nothing, and the functions of `std/str` accept it. `make str[n]` starts with null strings, and C functions may return them. `s == null`, `str.equals(a, b)` and `f"{s:?}"`, which shows `null`, tell it from `""`.
- **Format strings (`str`):** `f"x={x}, sum={a + b}"` (use `{{` and `}}` for literal braces). A layout may follow the value: `f"{price:.2}"`, see [Format Strings](#7-strings--format-strings).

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
| `i8`, `i16`, `i32` | — | Signed 8, 16 and 32-bit integers | True element size in arrays; `i32` is C `int` |
| `u16`, `u32` | — | Unsigned 16 and 32-bit integers | True element size in arrays |
| `u64` | — | Unsigned 64-bit integer (0..18446744073709551615) | C `uint64_t`; for hashes, bit sets, file formats and C libraries |
| `f32` | — | IEEE 754 32-bit float | C `float`; every operation rounds to 32 bits |

### Narrow Numbers

`i8`, `i16`, `u16`, `i32`, `u32`, `u64` and `f32` work everywhere `int` and `float` do: variables, parameters, fields, arrays, `Vec<i32>`, `Map<u16, f32>`, enums, constants, `match`, `print`, C functions and callbacks. Use them for graphics data, file formats and C libraries. Counts and indexes stay `int`.

```qed
let vertices: f32[] = [0.0, 0.5, -0.5, -0.5];    // 16 bytes
let indices: u16[] = [0, 1, 2];                  // 6 bytes
let sum: i32 = 2147483647;
sum += 1;                                        // -2147483648
let i = indices[1] as int;                       // an index is an int
```

- **Overflow** wraps around at the width of the type, as `int` does at 64 bits. This is defined behaviour in every backend.
- **Conversions** need `as`. To a narrower integer it keeps the low bits: `300 as i8` is `44`. From `float` or `f32` it converts to `int` first (toward zero, the nearest `int` if out of range, NaN to `0`) and keeps the low bits of that. A `u64` takes the nearest `u64` instead: `-1.5 as u64` is `0`, `1e30 as u64` the largest one. `x as f32` rounds to the nearest `f32`.
- **`u64`** holds what `int` cannot: it divides, compares, shifts right, converts to `float` and prints without a sign. `x as int` and `n as u64` keep the bits, so `-1 as u64` is `18446744073709551615`. A decimal literal above `9223372036854775807` is a `u64`; `0xFFFFFFFFFFFFFFFF` is one only where a `u64` is expected, elsewhere it is the `int` with these bits, `-1`. A result of written numbers has to fit: `0 - 9223372036854775808` is an error, and `18446744073709551615 as u64 + 1` wraps to `0`. `text.parse_u64()` reads the whole range.
- **Shifts** use the low 6 bits of the count, like `int`: an `i32` shifted left by 40 is `0`.
- **`f32`** arithmetic gives what C `float` gives. A literal takes the nearest `f32` of its `float` value. Printing writes the shortest text that reads back to the same `f32`; `x as float` shows the exact value: `0.1` becomes `0.10000000149011612`.
- **The prover** knows the range of each integer type and that it wraps, so `x + 1 > x` is not proven for an `i32` that may be the largest one. For a `u64` that may be above `9223372036854775807` it does not reason about products and divisors that are not constants; such conditions are checked at run time. About the value of an `f32` it proves nothing, as for `float`; such conditions are checked at run time.
- A struct, enum or import of the module called like one of these types keeps its meaning there.

### Compound Types

- **Raw pointers (`*T`):** e.g. `*int`, `*float`, `*u8`, `*str`, `*MyStruct`. Allocated with `new T[n]` (zero-initialized via `calloc`). Indexing `p[i]` steps by the size of the element: 1 byte for `*u8` and `*i8`, 2 for `*i16` and `*u16`, 4 for `*i32`, `*u32` and `*f32`, the size of the struct for `*MyStruct`, and 8 for everything else, such as `*int` and `*u64`. There are no runtime bounds checks on raw pointers. Where the allocation is visible in the same function (`let p = new T[n]`), the prover checks accesses like those of a slice and rejects a definite violation (`E0405`); all others are counted as `unchecked raw accesses` in reports.
- **Safe slices (`T[]`):** e.g. `int[]`, `float[]`, `u8[]`. Length-tracked heap buffers created with `[a, b, c]` or `make T[n]`. `make T[h][w]` makes `h` rows of `w` elements each, `make T[h][w][d]` one level more, and `make T[][n]` makes `n` empty rows. The elements of `make T[n]` and `new T[n]` are zero. For an enum such as `enum C { R = 1, G }` that is none of the variants: it prints as `C(?)`, and a `match` without `_` stops there. Elements that are functions or values of an interface are [empty](#empty-values). Fill the elements before you use them.
  - `arr.len` → `int` (always `>= 0`)
  - `arr.ptr` → `*T` (direct pointer for C FFI)
  - `arr[i]` is bounds-checked (`0 <= i < arr.len`), proven statically when possible.
  - `arr[start..end]` is a new slice with a copy of these elements. The end is not included; `..=end` includes it. Either end may be left out: `arr[..2]`, `arr[2..]`, `arr[..]`. It works for a `Vec<T>` too and always gives a `T[]`. `0 <= start <= end <= arr.len` is proven or checked like an index (`E0405`). To change a part of an array in place, pass the array and the two ends to the function.
- **Methods of lists:** a slice and a `Vec<T>` have the methods `sort`, `sort_by`, `contains`, `index_of`, `min`, `max`, `binary_search`, `lower_bound` and `join`, and with a function for each element `each`, `map`, `filter`, `fold`, `find_index`, `any`, `all`, `count` and `sort_by_key`; a slice also `reverse` and `is_sorted`: `names.sort();`, `words.join(", ")`, `people.sort_by(fn(a: Person, b: Person) -> int => a.age - b.age);`. They are the functions of [`std/sort`, `std/list`](#12-standard-library-std) and `std/str` and need no import. `sort` orders numbers and strings, `sort_by` everything else.
- **Functions without a name:** `sort_by(items, fn(a: int, b: int) -> int { return b - a; });`, or shorter, with a single expression: `fn(a: int, b: int) -> int => b - a`. Error messages call such a function `fn at line 12`. An array of functions has the type `(fn(int) -> int)[]`. A function that uses variables from around it is a [closure](#closures).
- **Function values (`fn(T1, T2) -> R`):** pointers to QED functions usable in locals, parameters, returns, struct fields, and calls (`let p = even; p(7)`, `pick(true)(9)`). Parameters and results may be structs and enums by value, so `map(list, load)` with a function that builds a `Row` works. Functions with `own` parameters or `requires`/`ensures` contracts cannot be coerced into plain function values (`E0301`/`E0402`); wrong arity is `E0318`; `null` is rejected (`E0301`) except for [C callback parameters](#11-c-interoperability-ffi). Calls through function values are real indirect calls and conservatively invalidate memory facts in the prover.
- **Structs:** `new Struct { ... }` creates a heap pointer `*Struct` (alias on assignment); `Struct { ... }` / `mod.Struct { ... }` / `Generic<T> { ... }` creates an inline copyable value stored directly in locals, frames, arrays, and call arguments (copies are independent; nested value fields occupy their full size; recursive value fields are rejected). Value structs with owning fields are rejected with a dedicated diagnostic; keep those behind `*Struct`.
- **Enums:** strongly typed named integer variants (`enum Color { Red, Green = 5, Blue }`).
- **Tuples:** `(int, str)`, see below.

### Tuples

A tuple holds two to eight values of any types (`E0232`). It is the short way to return several values:

```qed
fn divide(a: int, b: int) -> (int, int) requires b > 0 { return (a / b, a % b); }

let (q, r) = divide(17, 5);        // one variable for each member, `_` skips one
let t = (1, "a");                  // type (int, str)
println(t.0, t.1, t);              // 1 a (1, "a")
(q, r) = (r, q);                   // all values are computed first, then stored
for (name, age) in people { ... }  // the elements of a list of tuples
let (a, (b, _)) = (1, (2, 3));     // tuples inside tuples
```

- `(x)` is `x` in parentheses, both as a value and as a type. There is no tuple of one member.
- `==`, printing, `clone()` and generic arguments work as for a struct, and a tuple of allowed key types is a key of a `Map`: `new_map<(int, int), str>()`. `<` and `sort()` are not defined, use `sort_by`.
- `for (a, b) in map` takes the keys apart; `for key, value in map` gives keys and values.
- A tuple is stored by value and owns its members: `(node, 1)` takes `node` the way an `own` field does, and `(node.clone(), 1)` leaves it. `let (a, b) = f();` gives the parts to the variables. `let (a, b) = t;` only borrows them from `t`, `let (a, b) = move t;` takes them. To exchange members that own memory, write `(t.0, t.1) = (move t.1, move t.0);`.
- `result.0` names a member of the result in `ensures`.
- A C function cannot take or return a tuple (`E0301`).

### Closures

A function without a name may use the variables around it. Its type is `closure(T1, T2) -> R`; the word `closure` means something only there.

```qed
fn adder(n: int) -> closure(int) -> int { return fn(x: int) -> int => x + n; }

fn main() {
    let total = 0;
    [1, 2, 3].each(fn(x: int) { total += x; });
    println(total);                                       // 6
    let add = adder(10);
    println([1, 2].map(fn(x: int) -> int => add(x)));     // [11, 12]
}
```

What happens to a variable that the function uses:

| Variable | `fn(...)` | `move fn(...)` |
|---|---|---|
| a number, `bool`, `ptr`, function value or plain enum that is never changed | copied | copied |
| a string, slice, pointer, or an enum or struct value | borrowed: the closure must not outlive it (`E0406`) | an owner moves into the closure, which frees it exactly once |
| changed, in the closure or after it was made | shared: both see every change | the closure gets its own copy and keeps it between the calls |

- `move fn` is for a closure that leaves the function: `let n = 0; return move fn() -> int { n += 1; return n; };` counts its calls.
- A shared variable behaves like a field: it lives on the heap as long as the function around it runs, and `move x` leaves an empty value in it if `x` owns its value; `move` of a borrowed value gives a borrow and leaves the place as it is. The counter of a `for` loop can be copied, but not changed by a closure (`E0309`): every round has its own.
- A closure has one owner, like a string. It can be stored in a field, `Vec`, `Option` or `Map` value, returned, and replaced; its captures are freed with it. It cannot be compared or be a key (`E0301`), or be cloned (`E0317`). A closure that was moved away stops the program when it is called.
- A `fn(T) -> R`, named or not, fits where a `closure(T) -> R` is expected. The other way round is an error (`E0301`): a plain function pointer has no place for the captures. So C callbacks take only functions without captures.
- A variable whose first function uses no variables is a plain function pointer. Give it the type if it gets a closure later: `let f: closure() -> int = fn() -> int => 1; f = fn() -> int => s.len;`.
- `let fact = fn(n: int) -> int { if n < 2 { return 1; } return n * fact(n - 1); };` may call itself.
- A closure costs one allocation when it is made, if it uses variables. A call selects the function by the kind of the closure and calls it directly; a function without captures stays a plain pointer.
- A closure that you pass on counts as called any number of times, also never. A borrow that it stores in an object around it ends like one that you store yourself: after `[1].each(fn(i: int) { b.p = b.a; }); b.a = null;`, reading `b.p` is `E0406`. If the closure captured several objects of the same type, the borrow may be in, and from, each of them.
- The prover forgets what the function of a closure may write and keeps everything else. It does not know what a closure returns, so check the result with `if` or `assert` before you rely on it.

### Explicit Casts (`as`)

QED never converts a value between the numeric types (`int`, `u8`, `float`, `i32`, `f32`, ...) on its own. A number that is written out, or named by a `const`, takes the type of its place instead: `byte == '\n'`, `bytes[0] = 65`, `x * 2` and `let xs: float[] = [1, 2.5];` need no cast. One that does not fit is an error (`let b: u8 = 300;`, `E0301`). For everything else use `as`:

- Numeric ↔ numeric: `x as float`, `f as int`, `n as u8`, `b as int`
- `bool` → integer: `flag as int`, `flag as u8`
- `enum` ↔ `int`: `mode as int`, `mode as u8`, `1 as Mode`. The number has to be one of the variants: a constant that is not is an error (`E0314`), other numbers are an obligation like slice bounds
- Pointer ↔ pointer / `ptr` / `str`: `s as *u8`, `buf as str`, `p as ptr`, `raw as *float`

---

## 3. Variables, Constants & Operators

```qed
const MAX_ITEMS: int = 1024;
const MASK = 0xFF;               // type inferred
const DOUBLE_MAX = MAX_ITEMS * 2; // compile-time arithmetic supported
const PRIMES = [2, 3, 5];        // int[]
const DAYS = ["mon", "tue"];     // str[]
const GRID = [[1, 2], [3]];      // int[][]
```

A constant array is part of the program file: using it allocates nothing, `PRIMES.len` is known to the prover, and `PRIMES[7]` is a compile error. Its elements are numbers, `bool`, strings, enums without payload, or such arrays. Nobody can change, free or own it (`E0320`), also not through a function that writes to its parameter or a closure that captured it. C code that gets such an array must not write to it. `PRIMES[..]` makes a copy that you own. An array literal that a call only reads costs as little: `["in", "like"].contains(word)` allocates nothing. Constants may use each other in any order.

`let` outside of a function declares a variable of the module:

```qed
let hits = 0;
let verbose = false;

fn hit() { hits += 1; }
```

Other modules reach it as `stats.hits` after `import stats;`, or by name after `import stats { hits };`.

A variable can hold any value, also one that owns memory. Such a variable needs a type, unless its first value is a number, a `bool`, an enum without payload or a text:

```qed
import std.vec { Vec };
import std.map { Map };

let names: *Vec<str> = new_vec();
let ages: *Map<str, int> = new_map();
let title = "start";

fn add(name: str) { names.push(name.clone()); }

fn main() {
    add("Ada");
    ages["Ada"] = 36;
    title = f"{names.len} names";   // frees the old text
    println(title, names[0]);
}
```

- **Start.** The first values are computed before `main`: imported modules first, then from top to bottom. A first value may call functions, but none that uses a variable without a value yet (`E0320`). `qedc test` does the same once, before the first test. The tests of a run share the variables, so a test must not rely on their first values.
- **Ownership.** The variable owns what it holds. Assigning a new value frees the old one, `move names` takes the value out and leaves `null`, an empty slice or the empty variant. Give the variable a new value before other functions use it. Reading it gives a borrow, and this borrow ends with every call that may replace the value: `let s = names[0]; reset(); println(s);` is `E0406` if `reset` assigns `names`. Use `names[0].clone()` to keep the text.
- **Function values.** A function that uses a variable with memory, itself or through a call, cannot be stored or passed as a value (`E0406`), because nobody could tell which borrows its call ends. Functions that only use numbers, `bool`, enums without payload and function variables can.
- **End.** Nothing is freed when the program ends. The operating system takes the memory back, and no code runs that could still use it.
- **Proofs.** A call may change any variable that the called function writes, itself or through other calls. The prover then forgets its value and everything that it leads to.
- **Threads.** Every `let` of a module is mutable state that all functions share. `const` never changes.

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

Compound assignments (`+=` also appends to a `str`): `=`, `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`.

An assignment evaluates the indices of its target from left to right, then the value, then the path to the object. Every part runs once, also in `get(x).n += 1`. In `b.data[i] = b.grow()` the element goes into the buffer that `grow` left behind, and the bounds check uses its length.

A compound assignment reads the current value before it runs the right side: `x.n += f()` adds to the `x.n` from before the call. If a call finds the object, as in `get(x).n += f()`, that call and the read come after the right side.

Bitwise operators (`&`, `|`, `^`, `~`, `<<`, `>>`) require matching whole numbers (`int`, `u8`, `i32`, ...).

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

```qed
let kind = match c {
    'a'..='z' | 'A'..='Z' | '_' => "letter",
    '0'..='9' => "digit",
    _ => "other",
};
```

- Missing an enum variant without a wildcard `_ => { ... }` arm is a compile error (`E0319`).
- An arm takes several values with `|` and, for whole numbers, a range: `1..5` without the end, `1..=5` with it. A bitwise or in a pattern needs parentheses: `(1 | 2)`. Variants with payloads can share an arm that does not name them: `Shape.Circle(_) | Shape.Dot`.
- **Tuples and nested patterns:** `(0, _)`, `Some((name, 1))`, `Deep((Some(s), n))`. A name binds the part, unless it is a constant: `Some(LIMIT)` and `(LIMIT, _)` compare with `const LIMIT`, and `Some(config.LIMIT)` with one of another module. A local variable of the same name is an error there. (`let (a, b) = t;` without `else` only gives names.) The arms together have to take every value; the error names one that is missing (`E0319`). `match (a, b) { ... }` compares two values at once and takes neither of them. An enum inside of a pattern can hold a number that is no variant, as [described below](#automatic-safety-obligations): a `match` in which no arm takes such a value stops the program there, or is `E0319` under `--strict`. A `_` in the place of the enum takes it.

```qed
let text = match (x % 3, x % 5) { (0, 0) => "FizzBuzz", (0, _) => "Fizz", (_, 0) => "Buzz", _ => f"{x}" };
```

- An arm is a block or one statement that ends with `;` or `,`: `None => break,`.
- `match` also works on whole numbers of any size, `bool`, and `str` (wildcard `_` recommended).
- **Data-carrying enums** (`std.option.Option<T> = None | Some(T)`, `std.result.Result<T,E> = Ok(T) | Err(E)`, or custom `enum E<T> { A(T), B }`): constructors take the type from their payload, `let o = Some(0)`, or from the context: `None` and `Ok(0)` need a variable, parameter or return value with a type (`E0322`); patterns `Some(x)` bind a payload scoped to that arm; integer casts are forbidden (`E0314`). Ordinary `match` borrows the payload; `match move r` moves it out; a borrowed payload cannot escape/return past its owner (`E0406`).

### `if` and `match` as Values

```qed
let size = if n > 10 { "big" } else if n > 0 { "small" } else { "none" };
let port = match find_port(name) {
    Some(p) => p,
    None => { println("no port, using the default"); 8080 }
};
```

- A block ends with its value, an expression **without `;`**. An arm of `match` is a block or `pattern => value,`.
- Every branch gives the same type (`E0301`). A branch may leave instead, with `return`, `break` or `continue`. `else` is required, and a `match` has to cover every value (`E0231`).
- A variable declared inside of the branch gives its value away. A variable from outside is borrowed, as in `let a = b;`; write `move b` to take it.
- Neither these forms nor `?` can be used in contracts (`E0310`), in the condition or step of `for (;;)` (`E0324`), or inside `f"..."` (`if` and `match` only).

### `?` for `Result` and `Option`

```qed
fn load(path: str) -> Result<Config, str> {
    let text = read(path)?;          // Err: return it from `load`
    let port = parse_port(text)?;    // Ok: the payload
    return Ok(Config { port: port });
}
```

- A function that only succeeds or fails returns `Result<void, E>`: `return Ok;`, `match save() { Ok => { ... } Err(e) => { ... } }`, `save()?;`.
- `e?` is the payload of `Ok` or `Some`. For `Err` or `None` the function returns at once; deferred statements run and owned values are freed as with `return`.
- The function has to return a `Result` with the same error type, or an `Option` for an `Option` (`E0324`). `?` cannot stand inside of `defer`.
- `r?` on a variable moves the payload out, so `r` cannot be used after it.
- Operands still run from left to right: in `f(a(), b()?)` the call `a()` has run when `b()` fails.

A call whose `Result` nobody looks at is an error (`E0325`). Pass the error on with `?`, use `match`, or write `let _ = save();` to drop it on purpose. `_` may be declared any number of times.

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

```qed
for i in 1..=n { ... }                 // the end belongs to the range
for i, x in arr { arr[i] = x * 2; }    // index and element: slices, Vec, str
for key, value in ages { ... }         // a Map in insertion order; `for key in ages` too
for i in 0..n step 2 { ... }           // 0, 2, 4, ...
for i in n - 1..=0 step -1 { ... }     // from the last index down to 0
loop { ... }                           // until `break` or `return`
```

A step written as a negative number counts down. Any other step has to be positive: this is proven or checked (`E0405`).

`i`, `x`, `key` and `value` are ordinary variables: assigning to them changes neither the loop nor the container.

Both `break;` and `continue;` are supported (and run all active `defer` / RAII drops for exited scopes). A label names the loop that they mean:

```qed
outer: for y in 0..h {
    for x in 0..w {
        if grid[y][x] == wall { continue outer; }
        if grid[y][x] == goal { break outer; }
    }
}
```

`if let` and `while let` run a block only if the value matches a pattern of `match`:

```qed
if let Some(user) = find(name) { println(user.name); } else { println("nobody"); }
while let Some(job) = jobs.recv() { run(job); }     // a channel; `pop()` of a Vec gives the element itself
let size = if let Some(text) = word { text.len } else { 0 };
```

`let` with a pattern and `else` takes a value apart and goes on. The `else` block has to leave with `return`, `break` or `continue`:

```qed
let Some(user) = find(name) else { return "nobody"; };
println(user.name);          // `user` is known in the rest of the block
```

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

- **Parameter limit:** up to 8 integer/pointer arguments and 8 float arguments per function (`E0306`). A struct counts as one integer argument, whatever its size, also in an `extern fn`.
- **Return checking:** every control-flow path of a non-`void` function must return a value (`E0305`).

### Default Arguments

```qed
fn serve(host: str = "localhost", port: int = 8080) { ... }

serve();
serve("0.0.0.0");
serve("0.0.0.0", 80);
```

- The last parameters may have default values. A call leaves arguments out from the end. Methods and generic functions have them too, an `extern fn` does not.
- A default is a constant: a number, a string, a named constant of the module that declares the function, an enum variant, `null`, `None`, a function, an array of these (each call gets a new one) (`E0320` otherwise). For anything else take an `Option` and compute the value inside.
- The contracts of the function hold for default values as well. A function value (`let f = serve;`) takes all arguments.

### Entry Point (`main`)

Valid signatures for the entry module's `main`:

- `fn main()`
- `fn main() -> int`
- `fn main(argc: int, argv: *str) -> int`

### Built-in Functions

- `print(a, b, ...)` / `println(a, b, ...)` — prints any number of values (space-separated; `println` appends `\n`). Every value can be printed, see [Printing values](#printing-values). All arguments are evaluated first, then the text goes to C `stdout` in one write, so it keeps its order with C `printf`.
- `eprint(a, b, ...)` / `eprintln(a, b, ...)` — the same for standard error. A function of your own with one of these names takes precedence.
- `panic("message");` — writes out everything printed so far, prints `PANIC (file:line): message` to standard error and ends the program with code 1, from any thread. Nothing after it runs, also no `defer`, so no value is needed there: a function may end with it, and so may a branch of `if` or `match` that gives a value, and `let ... else`. Takes one `str`; use `f"..."` for other values. The prover treats the code after it as unreachable, so `if i >= xs.len { panic("index"); }` proves the bound for the rest. Anything of your own with this name takes precedence.
- `assert(cond, "message");` — ends the program with code 1 and `ASSERTION FAILED (file:line): message` if `cond` is false (used in runtime checks and `test` blocks).
- Every failed check does the same: a contract, an index, a division by zero, an allocation, a [deadlock](#deadlocks) and `assert` print their message to standard error, `RUNTIME CONTRACT VIOLATION: ...` for all but `assert`, and end the program with code 1. What was printed before is written out first, so standard output holds only what the program printed, all of it, and a terminal shows both in order. Only text that waits in a `Writer` of `std/io` is not printed yet, so call `flush()` on it.
- `prove(cond);` / `prove(cond, "message");` — compile-time formal proof obligation.
- `free(p);` — optional manual deallocation of a heap pointer, slice, or `*Struct` (statically verified against double-free and use-after-free). For a struct owner it recursively drops every `own` field with the same drop path as RAII, frees the owner once, and nulls the slot so branches/defer/auto-cleanup cannot double-free. The verification does not cover a pointer from a plain field, such as `free(w.e)`. The report counts these places, see "Counted, not checked" under [Borrowed Values](#borrowed-values).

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
- `self: StructName` takes a copy, as every parameter of that type does: `p.bump()` with a pointer `p` gets what `let v = p[0]` gives and leaves `*p` as it is. Parts that the struct owns still belong to the original, so `own self: StructName` is refused for such a struct called through a pointer (`E0406`). Methods of an interface take `self` without a type. Any other type of `self` is an error at the call (`E0301`).
- A method without `self` belongs to the type itself: `fn origin() -> *Vec2 { ... }` is called as `Vec2.origin()`. Enums can have them too, `Color.parse("red")`; generic types cannot be called this way. A method may have the name `new`: `Queue.new()`.
- Use `own self` if a method consumes/takes ownership of the receiver. Such a method needs a struct created with `new`; a struct stored by value has no owner to give away (`E0406`).
- A method called on a struct stored by value gets its address. If the method returns or stores `self`, that is a borrow of the variable, object or buffer that holds the struct.
- **Memory layout:** every ordinary struct field (`int`, `float`, `i32`, `f32`, `bool`, `u8`, `str`, `ptr`, `*T`, slices, enums) occupies an 8-byte slot; an inline value-struct field occupies its full recursively computed size (8-byte aligned). An `extern struct` has [the layout of C](#structs-with-the-layout-of-c) instead. Ordinary structs by value are internal ABI only (`extern fn` rejects them). Value-struct calls use a hidden destination pointer and explicit frame copies — no heap allocation.

### Enums

```qed
enum HttpCode {
    Ok = 200,
    NotFound = 404,
    ServerError = 500,
}
```

Variants without explicit values auto-increment from `0` (or `prev + 1`).

Enums have methods too, also generic ones and enums with payloads. An enum is a value, so `self` is a copy of it, not its address; `own self` takes the payload over:

```qed
impl HttpCode {
    fn is_error(self) -> bool { return self as int >= 400; }
}

let name = find_name(id).unwrap_or("nobody"); // Option and Result
let port = parse_port(text).unwrap();         // or ends the program: PANIC (main.qed:9): unwrap of Err(Empty)
let user = find_user(id).expect("no user");   // the same with your own message
```

An enum with memory inside (`str`, slices, pointers) is stored in an `own` field. This is how trees are written; deep ones are freed without a stack overflow, also when the way back to a node leads through other types:

```qed
enum Expr { Num(int), Var(str), Add(*Pair) }
struct Pair { own a: Expr; own b: Expr; }
struct User { own name: Option<str>; age: int; }

fn sum(own a: Expr, own b: Expr) -> Expr { return Expr.Add(new Pair { a: a, b: b }); }
```

`user.name.get_or("?")` reads the field, `pair.a = simplify(pair.a)` hands the value to a function with an `own` parameter and stores the result, `move pair.a` takes it out.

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

- Type arguments may be left out where the call tells them: `pick_second(10, 99)`, `new Pair { first: 7, second: 3.5 }`, `sort.sort(items)`. They come from the arguments first, then from the type that the context expects (`let v: *Vec<int> = new_vec();`), and number literals count last. If something stays open, name it: `new_vec<int>()` (`E0322`).
- Types are always written in full: `*Vec<int>`, `Pair<int, float>`.
- Generics are monomorphized at compile time with zero runtime overhead.

### Interfaces

An interface is a set of methods. A struct or an enum gets it with `impl ... for`:

```qed
interface Shape {
    fn area(self, scale: int) -> int requires scale > 0 ensures result >= 0;
    fn name(self) -> str;
}
struct Circle { own tag: str; r: int; }
impl Shape for Circle {
    fn area(self, scale: int) -> int { if self.r < 0 { return 0; } return self.r; }
    fn name(self) -> str { return self.tag; }
}

fn twice<T: Shape>(s: T) -> int { return s.area(2); }    // compiled for each type, a direct call
fn show(s: Shape) { println(s.name(), s.area(1)); }      // one function, the object decides
let shapes = new_vec<Shape>();                           // objects of different types
shapes.push(new Circle { tag: "c", r: 1 });
```

- Every method has `self` or `own self`, ends with `;` and has no body, no default arguments and no type parameters. An interface has no type parameters either (`E0233`). `interface` is still an ordinary name elsewhere.
- **Implementing:** the block stands in the module of the type; the interface may come from another one: `impl shapes.Shape for Circle`. Parameter names may differ, but their types, `own` and the result have to be the same. Missing, extra and different methods are `E0326`. A method that the type already has in a plain `impl` counts, so two interfaces can share one. `int`, `str`, slices and other built-in types cannot have interfaces.
- **Bounds:** `fn f<T: Shape + Named>(x: T)`, also on structs and enums. They are checked where the type arguments are known (`E0326`). As with every generic function, the body is checked for each type it is used with, so a method outside of the bound is found only then. In a bound a generic type works too: `impl<T> Shape for Box<T> { ... }`.
- **`Self`** is the type that has the interface: `fn before(self, other: *Self) -> bool;`. Such an interface can only be a bound (`E0327`).
- **Values:** `Shape` is a type for variables, parameters, fields, `Vec<Shape>`, `Shape[]`, `Map<str, Shape>`, `Option<Shape>` and tuples. `let s: Shape = circle;`, a field, an element and an `own` parameter take the object; dropping the value drops the object. An ordinary parameter borrows it: after `show(circle)` you still have `circle`. If the function keeps the value, declare the parameter `own`. A field of this type is always `own`.
- A value is never `null`, and there is no way to write an empty one: use `Option<Shape>`. Only memory that nobody has filled, such as `make Shape[n]`, holds [empty values](#empty-values). It is written without `*`. Printing shows the object, `clone()` copies it, `==` tells if both are the same object (enums compare their content). There is no way back to the concrete type: declare a method for what you need.
- **How it works:** a value of an interface is not a pointer with a table of methods, as in Go. The compiler makes an enum of all types in the program that have the interface (16 bytes: a number and the object), and a call selects the method by the number. So the prover and the memory checks see every call. The costs: all types have to be known at compile time, and **a generic type works only through a bound**: `let s: Shape = new Box<int> { ... };` is `E0301`. Put it into a plain struct that has the interface. An enum that has an interface cannot hold a value of the same interface directly, only in a struct behind a pointer.
- **Contracts:** each implementation is checked against `requires` and `ensures` of the interface, and gets them as its own. It may add an `ensures`, but not a `requires` (`E0326`). Whoever calls through `Shape` knows only the contract of the interface. It can use the parameters, `result`, literals and operators, but not `self`, constants or calls (`E0327`).

---

## 7. Strings & Format Strings

- `s.len` returns the byte length as `int` (`strlen`).
- `s[i]` is one byte, a `u8`: `s[0] == '#'`. `0 <= i < s.len` is proven, or checked at run time (`E0402`). A `str` cannot be changed through an index.
- A `str` ends with a zero byte and does not store its length, so `s.len`, and a check of `s[i]` that remains, go through the text. To walk through a large text by index, take `let b = s.bytes();` first: a `u8[]` with a copy of the bytes, whose length is known. `for b in s` needs no copy.
- `s[start..end]` is a copy of these bytes, with the same rules as for slices: `s[1..3]`, `s[..2]`, `s[2..]`, `s[0..=n]`. Ends outside of the text are an error; `s.slice(start, end)` moves them into the text instead.
- The functions of [`std/str`](#text) that take the text first are methods, and need no import: `s.trim().lower()`, `line.split(",")`, `"42".to_int()`, `name.starts_with("a")`.
- `"hello " + name` allocates a concatenated `str` (auto-freed via RAII, or bump-allocated inside an active `arena`).
- `f"count={v.len}, ok={flag}, braces={{}}"` formats any values into a `str` (auto-freed via RAII or allocated in the active `arena`).
- A layout after `:` has the form `[<|>][0][width][.precision][f|x|X|b|?|,]`:

| Example | Result | Meaning |
| :--- | :--- | :--- |
| `{3.14159:.2}` | `3.14` | Digits after the point (0 to 99), rounded. Only for `float`. |
| `{42:5}` | `   42` | At least 5 characters (1 to 999). Numbers go to the right, `str` and `bool` to the left. |
| `{name:<10}`, `{name:>10}` | `Ann       `, `       Ann` | Left or right. Width counts UTF-8 characters, not bytes. |
| `{-42:05}` | `-0042` | Filled with zeros after the sign. Only for numbers. |
| `{255:x}`, `{255:X}`, `{255:04x}` | `ff`, `FF`, `00ff` | Hexadecimal digits of a whole number. A negative one shows the bits of its type: 64 for `int`, 32 for `i32`. |
| `{5:b}`, `{5:08b}` | `101`, `00000101` | Binary digits. |
| `{name:?}` | `"Ann"` | Text in quotes, with escapes. Other values do not change. |
| `{names:,}` | `Ann, Bob` | Elements of a slice or `Vec` without brackets and quotes. |

- `print` and `f""` write a `float` as the shortest decimal that reads back to the same value: `0.1 + 0.2` is `0.30000000000000004`, `1.0` is `1`. Values from `0.0001` up to but not including `1e16` use plain digits, all others an exponent of at least two digits (`1e+16`, `2.5e-07`). The special values are `inf`, `-inf`, `nan` and `-0`.
- Because `str` is a C `const char*`, it passes directly to C functions (`fopen`, `puts`, `strlen`) and casts to `*u8` for byte-level indexing.

### Printing values

`print`, `println` and `f"{value}"` show a value the way it is written in a program:

| Value | Text |
| :--- | :--- |
| `Color.Green` | `Green` (its number is `color as int`) |
| `P { x: 1, name: "a" }`, also behind a pointer | `P { x: 1, name: "a" }`, or `null` |
| `Option.Some("a")`, `Result.Ok(1)`, `Option.None` | `Some("a")`, `Ok(1)`, `None` |
| `[1, 2]`, a `Vec` | `[1, 2]` |
| a `Map`, a `Set` | `{"a": 1, "b": 2}`, `{"a", "b"}` |

A type can choose its own text with a method `to_str`, which is then used everywhere, also inside of other values:

```qed
impl Money {
    fn to_str(self) -> str { return f"${self.cents / 100}.{self.cents % 100:02}"; }
}
```

A field that points to another object without `own` shows only the type of the object (`*Node`), because it may lead back. After 100 objects inside of each other the text ends with `...`. A pointer to numbers and a `ptr` print their address; for the address of an object write `p as ptr`.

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
- **`move a.b`:** takes the value out of an `own` field and leaves `null` there (an empty slice for `T[]`). An enum field gets its first variant without a payload, such as `None`, or else its first variant with a number, set to zero; if every variant holds memory, the move is an error. A plain field gives `E0321`: it has no ownership to give away. So does an enum of numbers without a variant equal to 0, because no variant could stay there.
- **Returning an owned local:** `return buf;` automatically moves ownership to the caller (no drop inside the returning function).
- **`move` of a borrowed value** has no owner to move: it gives a borrow and leaves the place as it is.
- **Temporaries and unused results** are freed too: the operands of `a + b` and `f"..."`, the result of a call that nobody stores, an argument built inside a call.
- **Order:** operands, arguments and elements are evaluated from left to right. An argument that a later argument of the same call releases is an error (`E0406`).
- **Paths may differ:** a variable that holds an owned value on one path and a literal or a borrow on another is freed exactly when it owns the value. This costs one hidden slot, and only for such variables.

### Borrowed Values

A value read from an owner (`b.data`, `v.get(i)`, `for x in v`, a function that returns one of its arguments) borrows from that owner. The compiler follows borrows through calls, fields, enums and loops, so you write no annotations. Using a borrow after its owner freed, replaced or moved that part is `E0406`, and the message names the owner and the line:

```qed
fn larger(a: *G, b: *G) -> *G { if a.n > b.n { return a; } return b; }

let m = larger(x, y); // borrows from both `x` and `y`
free(y);
println(m.n);         // E0406: 'm' points to freed memory
```

An `Option`, `Result`, enum or struct value whose payload is borrowed is a borrow as well: `fn find(v: *Vec<*User>, id: int) -> Option<*User>` returns a view into `v`, and nothing is freed twice. To move the payload of an `own` enum out, write `match move r { ... }`.

The same object may be passed twice. The call is an error only if the function uses one argument after it releases that memory through the other:

```qed
fn rename(a: *G, b: *G) { let old = a.name; b.name = "new"; println(old); }

rename(x, y);
rename(x, x); // E0406: 'rename' may release 'x' and use it after that
```

**Known limits.** Some harmless forms are refused with `E0406`, because the compiler cannot tell them from a real use after free:

- **A changeable closure called while a string is replaced.** If the variable `r` gets a closure in its `let` and never another one, a call `r()` counts as a call to this closure, also inside of other closures. A closure from a parameter, a field, a container, a function result or a variable that is assigned again may be any closure of its type. `s = s + f"{r()}";` is refused then if one of them replaces `s`, or if the statement is in a closure of this type itself. Call it in a statement before: `let n = r(); s = s + f"{n}";`.
- **A list whose nodes lead to other objects through plain fields.** `fn walk(w: *N) { if w == null { return; } update(w.peer); walk(w.next); }` is refused if `update` prints the plain field `n.text` and then replaces a string of another object, as in `n.c.s = n.c.s + "1";`: the `text` of a later node may be that string. Declare the field as `own text: str`, so that every node has its own copy.
- **An object without an owner that gets a borrow while other pointers may lead to it.** `new W { e: new E { ... } }` with a plain field `e` creates an `E` that nobody owns. After `b.e = w.e;`, the statement `w.e.text = c.s;` is refused, also if `c` lives long enough: `b` would lead to the string of `c`, and the compiler does not follow the change to `b`. A module variable, or a closure that stores such a pointer (`fn() { b.e = w.e; }`), counts as such another way to the object if its type allows it. Give the object its text first and share it afterwards, or declare `own text: str`.
- **An empty plain field next to one that is used.** The compiler merges what the plain fields of all objects of one type lead to. A read through `n.peer` may be refused because `n.other` leads to memory that was released, even if `peer` is always `null` there.
- **An argument inside of what the call takes.** `t.right = del(move t.right, m.key);` is refused if `m` points into `t.right`. Copy the value first: `let k = m.key; t.right = del(move t.right, k);`.

**Not found.** The compiler accepts these programs, although they read freed memory:

- **A pointer into a list that a closure or another function stores, if it gets the list through a field.** After `let f = fn() { l.tail = l.head.next; }; f();`, the statement `l.head.next = null;` frees the node and `println(l.tail.v);` is accepted. The same holds for a function that writes `e.list.tail = e.list.head.next;` for its parameter `e`: the caller learns that a pointer was stored, but not in which field. Store such pointers outside of closures, where the list is a variable or the parameter itself, as in a method of the list, or reset them when you cut the list.

- **A pointer in a node that stays, to a node behind it.** `list.head.near = list.head.next; list.head.next = null; println(list.head.near.val);`. Set `near` again when you cut the list.
- **A node that a `Vec` in another node owns.** `tree.last = tree.kids.get(0); tree.kids.clear(); println(tree.last.val);`, also after `pop` and `remove`. Reset the pointer, or read it from the `Vec` again.
- **An object taken from a slice of pointers.** `let v = [new_box(), new_box()]; let b = v[0]; b.p = b.a; b.a = null; println(b.p.v);`, also in `for b in v`. With a `Vec` it is `E0406`.

They can be `Q.E.D.` under `--strict`.

**Counted, not checked.** A plain field does not own what it points to, but its pointer can still be handed to an owner: `free(w.e)`, an `own` parameter, an `own` field, a tuple, or an enum that itself goes to an owner. The object is gone when that owner ends, and the compiler does not notice that other copies of the pointer still lead there. `b.e = w.e; free(w.e); println(b.e.n);` and, with `fn eat(own e: *E)`, `eat(w.e); println(w.e.n);` compile and read freed memory; `eat(w.e); eat(w.e);` frees twice. `free(w.e)` sets only this one field to `null`, so reading `w.e.n` after it crashes. Declare the field `own`, or set every copy to `null` in the next statement.

The report counts every such place in the program, also the correct ones, and `Q.E.D.` never covers them. `qedc verify` lists them:

```text
  [UNCHECKED] main: plain pointer 'w.e' is freed [main.qed:8]
Summary: 0 proven, 0 runtime-checked, 0 disproven, 1 unchecked free of a plain pointer — Q.E.D.
```

A pointer that C returned counts too when you free it. A generic function counts once, however many types it is used with. With `--json` the places are in `unchecked_frees`. The standard library is left out: it frees such pointers only right after its own C code returned them. Without this line in the report, nothing in the program frees a pointer whose owner the compiler does not know.

### Struct Field Ownership (`own` vs Raw `*T`)

```qed
struct Holder {
    items: int[];     // OWNING slice (always owned)
    own raw: *float;  // OWNING pointer (marked with `own`)
    next: *Holder;    // RAW non-owning C pointer (views, linked lists, FFI)
}
```

- **`T[]` fields, `own field: *T` and `own field: str`** are **owning**:
  1. Recursively freed automatically when the parent struct is dropped.
  2. Automatically freed whenever overwritten (`h.raw = new_ptr;`, with an `old != new` self-assignment guard).
- **Plain `field: *T` (without `own`)** is a **non-owning raw pointer** and is NOT freed when the struct drops.
- Storing an owned local into an `own` field (`h.raw = tmp;`) moves ownership out of `tmp`. A plain field that receives a local borrows it if the local is used later (`let v = View { s: name }; println(name);`), otherwise the value moves there. Storing a borrow where it may outlive its owner is `E0406`.
- **Borrows in plain fields are followed**, also when the object borrows from itself, moves to another owner or passes through a call, and when a function moves the pointer from one of its arguments to another one. Reading such a field after its owner released the value is `E0406`. Give it a new value or `null` first:
  ```qed
  lexer.word = lexer.text;  // `word: str` borrows from `own text: str`
  lexer.text = next;        // frees the old text
  lexer.word = "";          // without this line, reading `word` is E0406
  ```
- **A `ptr` that comes from C code is a handle.** The compiler does not know what it points to and does not check its lifetime. A `ptr` cast from a QED value is followed like that value.
- **Strings are copied when an owner needs one:** a literal or a borrowed string stored in an `own str` field, an `own` parameter, an enum payload or an element of `str[]` becomes a new owned string, so a literal is never passed to `free`. Use `move` to hand over a string without the copy. Slices and `*T` are never copied silently: storing a borrowed one where ownership is needed is `E0406`.
- **`str[]` owns its strings and `T[][]` its rows.** Storing a new element frees the old one. A row is never copied behind your back: `rows[0] = r;` moves `r`, `rows[0] = r[..];` stores a copy, and `move rows[0]` takes the row out and leaves an empty one there. To swap two rows write `let t = move g[0]; g[0] = move g[1]; g[1] = t;`. Other slices of pointers (`make *T[n]`, `[a, b]`) only refer to their elements, also in an `own` field: objects made right there, as in `Bag { items: [new Item { ... }] }`, are never freed. Use `Vec<*Item>`, which owns them, or `Item[]`.
- **A slice owns the enums in it** if a payload has memory of its own: a string, a slice, a struct with owning fields, or such an enum again. So `Option<str>[]` and `Result<Row, str>[]` free their payloads, a new element frees the old one, and `move items[0]` leaves the empty variant there. An enum whose payloads hold nothing but strings is copied where a string would be: `items[1] = items[0];`. Any other borrowed enum needs `items[1] = items[0].clone();`, else it is `E0406`. If the only memory behind an enum are plain pointers (`Option<*Node>[]`), the slice just refers to them, as a slice of pointers does. A slice of an interface always owns its objects.
- **Values stored in plain fields are not freed.** A plain `*T` or `str` field that receives a new object or a built string keeps it until the program ends. This includes a struct that a function builds from its own strings and returns: `fn label(k: int) -> Tag { return Tag { text: f"{k}" }; }` loses the text when `text` is a plain field, and frees it when it is `own text: str`. Mark the field `own`, or keep the owner somewhere else.
- **`own` needs something to own.** `own v: T` in a generic struct may turn out to be a plain struct or a `ptr`. Then the field borrows like a plain one, and reading it after the owner is gone is `E0406`. `move b.v` takes the value and empties the field in either case.
- **Taking a part and putting it back** (`let j = move db.journal; ...; db.journal = j;`) keeps the borrows between the parts of `db` if the function gets `db` itself. In a function that gets an outer object and writes `s.db.journal`, the compiler has to assume that another `Db` got the part, and a later read may be `E0406`. Pass `s.db` instead.

### Structs That Own Memory, Stored by Value

A struct with owning fields does not need `new`. It can lie in a variable, in a field of another struct, in a `Vec`, a `Map`, a slice, an `Option` or a `Result`, and that place owns it:

```qed
struct Row { own city: str; n: int; }
fn load(i: int) -> Row { return Row { city: f"city {i}", n: i }; }

let rows: *Vec<Row> = new_vec();   // the rows lie in one buffer, without a pointer each
rows.push(load(1));
rows[0].city = "Kazan";            // frees the old string
let first = rows.remove(0);        // `first` owns the row now
```

- **Every other value is a copy that shares the memory.** After `let r = rows[0];`, in `for r in rows` and in a parameter `r: Row`, plain fields are copied, and strings, slices and pointers still belong to the original. A copy is a borrow: when the original frees or gives away one of these parts, using the copy is `E0406`.
- **A copy must not replace or give away what it shares** (`E0406`). Write to the original (`rows[i].city = ...`), or take the parameter as `own r: Row` or `r: *Row`. Changing a plain field of a copy only changes the copy.
- **`move` takes a struct out of its place**: `move r`, `move pair.a`, `move rows[i]` for a slice. An emptied field or element holds `null`, empty slices and zeros, and a function in it is [empty](#empty-values). Elements of a `Vec` leave with `remove`, `swap_remove` or `pop`, those of a `Map` with `take(key)`.
- A field of such a type is always owned, with or without `own`.
- A variable has to own its struct on every path or on none. `let b = a; if c { b = load(2); }` is an error: use `move a`.
- A `Vec` or a `Map` itself is not stored by value. Keep it behind a pointer: `own items: *Vec<T>`.

### Copies With `clone()`

`x.clone()` copies a value together with everything it owns: strings, slices, `own` pointers, lists, trees, `Vec`, `Map` and enum payloads. After that the two values have nothing owned in common:

```qed
let a = rows[0].clone();   // a full copy, `rows` may change or go away
a.city = "Omsk";
backup.push(row.clone());
```

- Plain `*T` and `str` fields are not owned, so the copy refers to the same objects. A `prev` or `parent` pointer of a copied structure still leads into the original.
- A method `fn clone(self) -> T` of the type itself comes first.
- An owned pointer to a raw buffer (`own data: *int` from `new int[n]`) does not know its length, so a type with one needs its own `clone` (`E0317`). Use a slice instead.
- Numbers, `bool` and structs without owned fields are copied by `=` already. `clone()` works on them too, which helps in generic functions.

### Linked Structures

Owned links need no manual `free`. Dropping the head frees the whole structure, and a list of millions of nodes does not overflow the stack:

```qed
struct Node { val: int; own next: *Node; }
struct Stack { own head: *Node; }

impl Stack {
    fn push(self, val: int) {
        self.head = new Node { val: val, next: move self.head };
    }
    fn pop(self) -> int requires self.head != null {
        let node = move self.head;
        self.head = move node.next;
        return node.val; // `node` is freed here
    }
    fn remove(self, val: int) {
        let at = self.head;
        while at != null && at.next != null {
            if at.next.val == val {
                at.next = move at.next.next; // frees the node in between
            } else {
                at = at.next;
            }
        }
    }
}
```

A variable that walks through a structure (`at = at.next`) stays valid when the statement frees or replaces something below it, as `at.next = null;` does, and so does a `prev` that follows behind it. A variable that points to the freed part itself, or somewhere below it, does not: after `let n = at.next; at.next = null;`, reading `n` is `E0406`.

If the nodes have a plain field for nodes of the same structure, such as `prev`, the compiler knows less about a second variable. A loop with `before.next = move at.next;` is refused then. Use one variable, and take the node out first: `let gone = move at.next; at.next = move gone.next;`.

Nodes may also point at each other through plain fields (`tail`, `prev`, `parent`). Set these pointers to `null` or to another node when you free the chain they lead into: after `list.head = null;`, reading `list.tail` is `E0406`. The same holds when a node loses the ones behind it, as in `list.head.next = null;`, also if another function does it or if a variable took the nodes with `move` and freed them.

A plain pointer that lies in a node which stays, and nodes that a `Vec` in another node owns, are [not checked yet](#borrowed-values). Set these pointers again yourself.

The compiler does not tell the nodes of one chain apart, so it asks what happened to the `own` link:

- The link was `null` before. Nothing is freed, and all pointers stay right. Say so with a test if the compiler cannot know it: `let last = list.tail; if last.next == null { last.next = new Node { ... }; }`. Without the test, `list.tail` cannot be read after the store. `list.tail.next = new Node { ... }; list.tail = list.tail.next;` needs no test, because `list.tail` gets a new value.
- The old nodes were moved out and are still there, as when a node is inserted or removed or a list is reversed. All pointers stay right.
- Otherwise nodes are freed, and every plain pointer that may lead to one of them must get a new value before it is read. In a tree this includes pointers into the other branches: after `tree.root.left = null;`, set `tree.last` again, even if it was on the right. To replace a borrow in the plain field of a node, set and reset it through one variable: `let n = list.head; n.tag = name; n.tag = "";`.

A plain field may point to a node shortly before the node gets its owner:

```qed
struct Node { val: int; own next: *Node; prev: *Node; }
struct List { own head: *Node; tail: *Node; }

fn push_front(l: *List, v: int) {
    let n = new Node { val: v, next: move l.head, prev: null };
    if n.next != null { n.next.prev = n; } else { l.tail = n; }
    l.head = move n;
}

fn push_back(l: *List, v: int) {
    let n = new Node { val: v, next: null, prev: l.tail };
    if l.tail == null { l.tail = n; l.head = move n; }
    else { let old = l.tail; l.tail = n; old.next = move n; }
}
```

If `l` is a parameter, `n` has to move into the same structure on every path, and only `if` and stores of simple values may stand in between. A call, a `let`, a loop or a `return` there is `E0406`: move the node first and set `l.tail = l.head;` after that.

Some structures cannot keep such pointers yet. A cache with a doubly linked list whose nodes are owned by a `Map` and moved to the front on each use is refused; store indexes into a `Vec` instead of `prev` and `next`. A variable that points to the first node ends when a node is inserted before it (`n.next = move l.head; l.head = move n;`): read it from the list again.

The elements of a `Vec` are not told apart either. Before you remove elements that others point at, reset the field in all of them with a loop that has no `break` and skips nothing: `for a in actors { a.target = null; }`.

There is one case the compiler does not check. If you take a node out of a chain and keep the rest (`let n = move list.head; list.head = move n.next;`), it does not know which of these plain pointers led to `n`, and trusts them when `n` is freed. The same holds for several nodes that are skipped at once behind a node: `let r = move c.next.next; c.next = r;`. Skipping several nodes at the start of the list is checked: after `let r = move cursor.next; list.head = r;`, set `list.tail` again. Only `list.head = move list.head.next;`, also with `let n = list.head;` before it, counts as taking out one node. Reset the pointers yourself, as in `if list.head == null { list.tail = null; }`. A node with two `own` links to other nodes may take a whole branch along, so after such a removal the plain pointers must be set again.

### `Vec<T>` Bounds & Ownership

- `m[key]` on a `Map` is `m.at(key)`: a missing key stops the program, so ask `m.contains(key)` or use `get` when it may be missing. `m[key] = value` inserts or replaces, `m[key] += 1` needs an existing key. `m[key].x = 5` changes a struct where it lies, and `m.take(key)` removes the entry and returns `Some(value)`, or `None`.
- `v[i]` is `v.get(i)`, and `v[i] = x` is `v.set(i, x)`. The prover treats `v[i]` and `s[i]` (a byte of a text) like the index of a slice: an index that is always out of range is an error, and one that may be gets a runtime check (an error with `--strict`). A call that you write out, `v.get(i)`, has a `requires`, so it is an error if some input of the function breaks it. An element that is a struct by value can be changed in place: `v[i].x = 5`, `v[i].move_by(2)`. `let p = v[i]` copies such a struct. This also works in containers of containers: `grid[y][x].on = true`. A write that would only reach a copy nobody sees, like `make_point().x = 5`, is `E0301`.
- `new_vec<T>()` establishes `len == 0`; `get`/`set` require `0 <= idx < self.len`; `pop` requires `self.len > 0`.
- The fields of `Vec`, `Map`, `Set` and `StrBuf` can be read everywhere (`v.len`, `v.data` for a C call), but only the standard library writes, moves or frees them or builds these structs from a literal (`E0313`), since every index check relies on them. One exception: `v.len = n` shortens a `Vec` or the text of a `StrBuf`. It requires `0 <= n && n <= v.len`, proven or checked like every `requires`. If the elements own memory (`Vec<str>`, `Vec<*Node>`), use `truncate(n)`, `clear()` or `pop()`. Structs of your own are not affected.
- Verified effect summaries make `push` prove `len == old_len+1`, `pop` prove `len == old_len-1`, `clear` prove `len == 0`, and `set`/`get` preserve `len` across aliases (facts are invalidated by unknown calls, loop exits, and conflicting joins).
- `get` borrows an element (mutating/clearing/moving the container while the borrow is live is `E0406`), `pop` transfers ownership, `set` releases the displaced element, and `clear`/drop destroy exactly the live `0..len` range. The `own data: *T` of a container only frees the backing buffer, the container frees the elements (for a field that holds one object, see the next point); growth moves elements without freeing them.
- A field `own a: *A` of your own generic struct holds one object, which is freed with everything it owns. It is an array instead if your program works with arrays of that type: it calls `new T[n]` for it, uses `p[i]` on a `*T`, or casts to `*T`. This matters only for structs that own memory. The elements of an array are up to the container: free them in a method, for example by giving each one to a function with an `own` parameter. The answer holds for all such fields with the same `T`, so in a program with arrays of `World` a `Pair<World>` does not free what its `World` owns. A container with an array also needs its own `fn clone(self)` (`E0317`).
- `p[i]` on a pointer to one object is a borrow of that object. Only an element of an array can be given away with it (`E0406`).

### Static Memory Safety Errors

| Error | Caught Condition |
| :--- | :--- |
| `E0406` | Use after free or move on any path (branches, loop iterations, `break`, `continue`), a borrow whose owner freed, replaced or moved that part, a borrow that would outlive its owner, a borrowed value where ownership is needed, a call that releases one argument and then uses another that depends on it |
| `E0407` | Double free, freeing a borrowed value or a literal, freeing a value of an `arena` |
| `E0408` | Returning an arena-allocated value or storing it into a variable declared outside the `arena` |
| `E0410` | Changing or releasing a container while a `for` loop goes over it, also through a call |
| `E0420` | A value that another part of the program may reach crosses to a [thread](#threads), or a handle of `std/thread` or `std/tcp` is opened outside of its module, or a C function of `std/thread` is called there |

### `str` Ownership & Returning `str`

- String literals (`"hello"`) live in read-only memory and are never freed.
- Constructed strings (`f"..."`, `a + b`, `str.concat`, `str.slice`, `str.trim`, and user functions that return a built string or `buf as str` on some path) are **heap-owned** and automatically freed via RAII (or bump-allocated in the active `arena`).
- A function that returns a built string on one path and a literal or a borrowed string on another returns a copy on the second one, so the caller always owns the result.
- In structs, `own text: str;` is an owning string field (auto-freed on drop and overwrite; a literal or a borrowed string is copied into it). Plain `text: str;` is non-owning (for static literals or externally owned buffers).
- Storing `buf as str` into a struct field (`new Token { text: buf as str }`) or returning `return buf as str;` automatically transfers ownership of `buf` (no premature free on function exit).

### `defer`

Executes single statements (`defer fclose(f);`) or multi-statement blocks (`defer { cleanup(); log(); }`) in strict **LIFO** order on every exit path of the enclosing block (`return`, `break`, `continue`, or normal fallthrough). Return values of non-`void` calls in `defer` are freed. All `defer` statements run before the variables of the blocks that end are freed, so they may use every value that is still alive there.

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

**Known limit.** An array of an `arena` does not free heap values that a nested block puts into it: after `let v = [row(1)]; for i in 0..n { v[0] = row(i); }` inside an `arena`, with a function `row` that builds a struct, a slice or an enum with memory of its own, those values stay allocated until the program ends. Nothing dangles, and strings are not affected. A copy made with `v[..]` or `v[a..b]` has an owner of its own and is freed, unless the function uses it in a way that only the `arena` allows, such as storing values of the `arena` in it. Build other arrays outside the `arena`, or use a `Vec`.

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
- `ensures <bool>` — postconditions verified on every exit, after the deferred statements (`result` binds the return value, `E0401`). Functions without a result are checked at their end too. A parameter in `ensures` means the value the caller passed, even if the body assigns the parameter or changes a struct, enum or tuple in place. That value is a copy of the fields: memory behind a pointer or a slice is read at the exit. If the body has released or moved a part of such a parameter, `ensures` cannot use the whole of it (`E0406`), even if the part got a new value; a number in it, like `p.x` or `p.name.len`, always works.
- `invariant <bool>` — loop invariants checked on entry (base case) and preserved across loop body (inductive step, `E0403`).
- `prove(<bool>);` — inline compile-time assertion (`E0400`).

### Contracts Have No Side Effects

A proven contract does not run, one that is left runs once, and an `invariant` runs again and again. All of them have to leave the same program behind, so `requires`, `ensures`, `invariant` and `prove` may only read what was there before (`E0411`):

```qed
struct Box { own xs: int[]; }
fn cut(b: *Box) -> bool { b.xs = [1]; return true; }
fn first(b: *Box) -> int requires cut(b) { return 1; }
// error[E0411]: the 'requires' in 'first' has a side effect: 'cut' changes the field 'Box.xs' at main.qed:2
```

- Refused are writes to fields, elements and variables of modules, `free`, `move` out of a field, giving a value to an `own` parameter, printing, files, locks, random numbers, and C functions that may do any of this. It does not matter how many calls lead there, or whether the call goes through a method, an interface, a function value or a closure. The contracts of the called functions follow the same rule.
- A contract may change what it creates itself: strings, a local `Vec` or `Map`, a sorted copy. Recursion and the reading functions of `std` work too.
- `assert(cond, "msg")` always runs, so it may have effects. Inside a function that a contract calls it may not.
- A method that changes a struct changes the object that holds it: `prove(b.p.up())` is refused also when `p` is stored in `b` by value. On a copy it is allowed: `let c = b.p; return c.up();`.
- Of your own `extern` functions a contract may call only those of `libm` that take and return nothing but numbers, such as `extern fn sqrt(x: float) -> float`. The compiler cannot see what other C code does, whatever its name. If you declare one C function twice, the declaration that says less about it counts for both.
- The names in `libm` and the C functions that `std` declares are trusted. If you link a C function of your own under such a name, such as `sqrt` or `access`, it must not change anything that QED can see.
- A contract may not call a function value that C may have put there. That is so for every value of a function type if C gets a pointer to a place with such a value, also as `ptr` or behind `...`, or if the program casts such a pointer to another type or back: after `log_c(s as ptr)` a contract cannot call `s.check`. Let the contract call a function by its name, or call the value first and use its result.
- Some functions of `std` that look like reading are refused too: a `json.Document` remembers the last array item, so `item`, `find` and everything that takes a path (`text`, `integer`, `has`) change it (`member` and `text_at` do not), `os.args()` builds its list anew, and `fs.read_file` opens a file. Call them first and use the result.
- A proven contract does not run, so it also does not stop the program where a function it calls would: at a `panic`, a failed `assert`, an `unwrap()` of nothing or an endless loop. The prover concludes nothing from the end of such a function. If the stop matters, use `assert`, or call the function before.
- To check the result of a call with an effect, make the call first: `let ok = cut(b); prove(ok);`.

### Automatic Safety Obligations

Even without writing contracts, the prover automatically checks:
- **Division / modulo by zero (`E0404`):** `divisor != 0` on `/` and `%`.
- **Machine integer bounds:** fresh `int`s, call results, and slice lengths carry i64 range facts; linear arithmetic is only retained when the operation's result range is proven on the current path, otherwise contracts become `Unknown`/strict errors rather than false proofs. Use `requires x < 9223372036854775807` before `x + 1` when no path bound is available.
- **Slice bounds (`E0405`):** `0 <= i && i < arr.len` on `arr[i]`, `0 <= start && start <= end && end <= arr.len` on `arr[start..end]`.
- **Non-negative allocation size (`E0405`):** `n >= 0` on `make T[n]` and `new T[n]`.
- **Raw pointer bounds (`E0405`):** `0 <= i && i < n` on `p[i]` after `let p = new T[n]` in the same function (also through a cast, `arr.ptr` or `s as *u8`). The rest is not an obligation: a raw pointer carries no length, so there is nothing to prove or to check at run time. Reports count these places (`22 proven, 0 runtime-checked, 0 disproven, 3 unchecked raw accesses — Q.E.D.`, JSON `unchecked_raw_accesses`), once per instantiation of a generic function. `Q.E.D.` never covers them; use slices where you can.
- **Enum values (`E0314`, `E0319`):** `n as Mode` has to be a variant of `Mode`, so that a `match` without `_` can rely on it. In hybrid mode an unproven cast is checked by the `match`es on that enum. The same check stays, and is an error under `--strict`, for an enum whose storage can be filled without a cast: by `make Mode[n]` if no variant is `0`, by C code (in any of the ways [below](#what-the-prover-knows-about-memory)), or through a pointer cast. The same goes for a place that `move` emptied if no variant is `0`, the parameters of a function that C calls, an unproven cast in a contract, and elements read through `v.data` of a `Vec`. A `_` arm needs no proof. All of this holds for enums inside of tuples and payloads too (`Some(Mode.Fast)`): such a value never gets into the arm of another variant. Only the tag of an enum with payloads is taken at its word: after a pointer cast to such an enum, as after any cast to a pointer of another type, it is up to you that the memory really holds one. For every other enum the prover knows that a value is one of the variants: with `enum E { A = 5, B = 9 }`, `e as int` is 5 or 9, and `table[color as int]` needs no check if the table has an element for each color.
- **Null pointer dereference (`E0409`):** indexing or accessing fields on a statically known `null` pointer.
- **Empty values (`E0409`):** a call of a function value, or a use of an interface value, where nothing may have been stored. See [below](#empty-values).

### Empty Values

A function value and a value of an interface are never `null`, and you cannot write an empty one. Memory that nobody has filled holds zeros all the same:

```qed
let fs = make fn(int) -> int[2];
fs[0] = double;
println(fs[0](4));    // 8
println(fs[1](4));    // RUNTIME CONTRACT VIOLATION: this function value is empty at main.qed:4: nothing was stored there yet
```

- **Where they come from:** `make T[n]` and `new T[n]`, also inside of structs and tuples and in generic functions; a struct that `move` emptied; `v.data` of a `Vec` and `m.keys` or `m.vals` of a `Map`; memory that C code fills or returns; pointer casts. `[a, b]`, `Vec`, `Map`, sorting, `map`, `filter` and threads never hand one out, and a module variable cannot be read before it has its first value (`E0320`).
- **What happens:** a call of the function, a method of the interface, `==` and `clone()` stop the program with a message. Reading, copying and dropping an empty value does nothing wrong. `println` shows `Shape(?)`, and `0x0` for a function.
- **Under `--strict`** each such use needs a proof (`E0409`), and the hint names the place that makes the empty value. The prover follows function values in variables but does not remember which elements of a slice you have filled, so strict programs use a list `[f, g]`, a `Vec`, or `make Option<Shape>[n]`, whose elements start as `None`. For an interface, one source in the program is enough: its methods are checked as a whole, even where you call none of them.
- **Objects that C keeps:** a callback often gets your object back as a `ptr`: `let app = raw as *App;`. Nobody can prove that C has left it alone, so a function or an interface value in it is checked while the program runs, and `--strict` accepts the program but counts the check like an `assert`: `OK (asserts remain)`, not `Q.E.D.` An `extern fn` that takes or returns a `*App`, and a cast to `*App` from memory that was never one, need the proof.
- **Costs:** a program that has no such place for a type gets no checks for it.
- An enum with payloads and no variant `0`, such as `enum E { N = 1, A(int) }`, behaves like any enum that may hold a number of no variant: a `match` without `_` stops there and is `E0319` under `--strict`.
- An empty function that you pass to C is a null pointer there, as `null` is.

All of this holds inside `requires`, `ensures`, `invariant` and `prove` too: `ensures 64 / x == 64 / x` needs `x != 0` (`E0404`), and a call in a contract needs the `requires` of its function (`E0402`). `&&` and `||` skip their right side, so `x != 0 && 64 / x > 1` is fine. If something in a contract is not proven, the whole contract stays as a runtime check.

### What the Prover Knows About Memory

- Facts about struct fields survive until some code may write the field: through any pointer that can refer to the same object, in a callee, in a loop, or in a `defer`. Copies of value structs are independent. After `move a.b` the field is known to be `null`, or a slice without elements.
- `s.len` of a string is a stable, non-negative value until bytes may be written through a `*u8`.
- A pointer that is also used with another type (`s as *int`, or `*T` passed as `ptr`) may change every field of the types involved.
- An `extern fn` may write whatever its arguments lead to: through pointers, arrays, the fields of structs and a `ptr`, also behind `...`, and also if it is called through a variable, a parameter or a field. A call through a function value may run C code if an `extern fn` of that type is used as a value, or if C may have stored a function there. An `extern fn` that gets no pointer is assumed to leave the memory of the program alone, unless C has got a function of the program: as an argument, behind `...`, or in an object. That function may then run during any call of C code.
- A typed pointer that C returns, passes to a callback or writes into memory may lead inside of any object C has seen: after `extern fn inside(r: *R) -> *u8;`, a write through any `*u8` forgets the fields of `R`. C code is trusted in one thing: a `*T` leads to a whole `T`, or to an array of them. The C functions that `std` declares are trusted to do what they say. A function that your program declares is not trusted because of its name, even if it is called `free`.
- `place = value` runs the indices inside of `place` first, left to right, then `value`, then the calls that lead to the object. If one of them replaces a pointer or slice that leads to the place, the store and its bounds check use the new one.
- `slice[index]` and call arguments are read left to right. If the index or a later argument may replace a slice or string that was read before it (`p.buf[p.grow()]`, `sum(p.buf, p.grow())`), its length is unknown and `--strict` rejects the proof. Put the result of the call in a local variable first.
- A method works on the struct itself, not on a copy, also when the receiver is a value struct in a local variable, a field or an element (`v.set(1)`, `h.p.set(1)`, `a[i].set(1)`).
- When a later argument of a call changes a struct that an earlier argument passes by value, the callee may get the old or the new fields. The prover assumes neither.

### `Hybrid` vs `--strict` Mode

- **Hybrid mode (default):**
  - `Proven` → zero runtime overhead.
  - `Disproven` (with concrete counterexample) → **compile error**. The compiler runs the function on the values before it reports them, so the check really fails for them. A state that no input leads to is not a counterexample: a value that a loop, a call or a write through another pointer left unknown makes the obligation `Unknown`. If the function cannot be run here (it calls C code), it is an error only if the check fails for every value. A `match` that C code may give a number without a variant is an error only if a run shows such a number.
  - `Unknown` (e.g. the contents of slices, floats, products of three unknowns) → emits a fast runtime check. The work for one function has a fixed limit, counted in steps and not in time, so no program keeps the compiler busy forever and each machine gives the same verdicts. Checks beyond it are `Unknown`; split a very large function if you hit it.
- **Strict mode (`--strict`):** every obligation must be `Proven` statically; any `Unknown` obligation fails compilation with an explanation.
- **`strict fn`:** the same rule for one function or method and the closures in it, in every mode: `strict fn at(a: int[], i: int) -> int requires 0 <= i && i < a.len { ... }`. Callers in the default mode still get a runtime check of a `requires` that they do not prove. `strict` is an ordinary name everywhere else.
- **What stays at run time in both modes:** `assert` is a check of the running program, not an obligation. `--strict` accepts it, and the prover relies on it in the code that follows. The report says which ones can stop the program: an `assert` that always holds is `[PROVEN]`, any other is `[RUNTIME]` and counted, and so is a `panic` that may be reached. Each call of `unwrap()` or `expect()` in the program is `[RUNTIME]` too, at the line of the call; the prover does not try to prove it, not even after `is_some()`, so use `match`, `if let` or `else` where you want `Q.E.D.` (`5 proven, 2 runtime-checked (2 by assert), 0 disproven — OK (asserts remain)`, JSON `"runtime_checked":2,"asserts":2`). `Q.E.D.` means that no such check is left in the program itself. It does not cover the asserts inside of the standard library, such as the one for the missing key of `m[key]`: they are `[LIBRARY]`, and a line below the summary counts them (`9 checks inside the standard library stay at run time`, JSON `library_checks`, not part of `runtime_checked`). The check that a closure was not moved away belongs to the library if only the library calls closures of this type, as in `xs.map(f)`, and to the program otherwise. The asserts in `test` blocks are not counted, they are the test. Use `prove` for what has to hold statically. A range with a `step` contains such a check: it stops if the end is so close to the largest or smallest `int` that the counter would overflow.

### Reading the Report

- A check that is not proven says which part is missing: `not known here: i < a.len` (JSON `missing`). Strict errors carry the same text in their hint. It is left out when the fact has no short form in the names of the program.
- `[PROVEN]` is a fact, `[RUNTIME]` a check that stays in the program, `[LIBRARY]` one that stays inside of the standard library. Proofs after an `assert` rely on it, also with `--strict`. There is no unchecked `assume`: a wrong one would turn into a false proof.
- `qedc verify file.qed --facts 12` prints what is known in front of the statement at line 12, also if the program has an error: ranges, equations and the conditions on the way there. `--facts vec.qed:40` asks about another file, by its name in the report. A generic function has an answer for each type it is used with. A fact with no short form in the names of the program is left out.

### Tips for `--strict` Proofs

- Prefer `for i in 0..arr.len`, `for x in arr`, `for x in vec` (canonical `std.vec.Vec<T>`), and `for b in "UTF-8"` (bytes as `u8` up to the first NUL) — QED evaluates the source and length once, injects loop bounds invariants (preserving `arr.len` across element writes), and rejects mutating/moving/freeing a live Vec source via alias or mutating call with `E0410`.
- The counter of `for i in start..end` stays in its range for any `start` and `end`, unless the body assigns the counter.
- A counter that only the last statement of a `while i < limit` body increases never goes below its first value, and one that only decreases in `while i >= limit` never goes above it. This needs no `invariant`, also with more conditions (`while i < a.len && a[i] == 0`), if the last change cannot overflow. Ranges with a `step` follow the same rule.
- Constant-divisor integer division (`x / 2`), modulo (`x % 4`), and right-shifts (`x >> 1`) on non-negative expressions (`x >= 0`) are modeled as exact linear bounds, and a left shift by a constant (`1 << 16`, `x << 3`) as a multiplication — textbook binary search (`lo + (hi - lo) / 2`) proves directly in `--strict`.
- `ensures result.len == arr.len + 1` works on slice-returning functions and propagates to callers (`let ps = prefix_sums(data);`).
- `assert(cond, "msg");` injects `cond` into subsequent path facts for the prover.
- An `int` field that no statement of the program can make negative counts as `>= 0` everywhere, such as `v.len` of a `Vec` or a counter that starts at 0 and only goes down behind `if self.used > 0`. QED finds these fields itself by checking every write. One write that may store a negative number (or overflow, as `self.n += 1` without a bound), C code or a cast pointer that reaches the struct turns it off. Other facts about struct fields (`self.cap`) do not cross method boundaries; read into a local (`let cap = self.cap; if cap > 0 { ... }`) to refine with branch guards.
- Many loops need no `invariant`. Where a check would stay unproven, QED looks for bounds of the `int` variables that the loop changes, and for differences between them: `i <= j`, `kept <= i`, `k == i + j`, a variable that stays between 0 and a limit from a condition or a `%`. It uses only what it proves for the first iteration and for every way to the next one or out through `break`. So `partition`, `merge`, a two-pointer scan or insertion sort prove as written. A large program shares a limit for this search between the functions where only checks that you did not write are open, so some of these may stay. It is thorough under `--strict`, in a `strict fn`, and where a `prove`, `ensures` or `invariant` is open.
- Everything else about a variable that a loop changes is forgotten, and so are struct fields and slice elements. State these facts in `invariant` clauses, checked before the loop, at the end of the body and at `continue;`.
- A product of two unknowns has bounds when both factors do: `cells[y * w + x]` proves from `cells.len == w * h`, `x < w`, `y < h` and upper bounds of `w` and `h` (without them `w * h` may overflow). `a / b` and `a % b` with an unknown `b > 0` are related by `a == b * (a / b) + a % b`, and `x & mask` with a non-negative `mask` is in `0..=mask`.
- You can attach contracts to `extern fn` declarations (e.g. `extern fn strlen(s: str) -> int ensures result >= 0;`) so the prover knows their postconditions.
- Note: `qedc verify file.qed` only verifies generic `struct`/`impl`/`fn` templates once instantiated from a caller or `test` block.

---

## 10. Modules, Imports & `qed.toml` Projects

### Import Syntax

All of the following forms are supported (both `/` and `.` separators work identically). The lines are separate examples: one file may take a name such as `clamp_i` only once (`E0252`).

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

These names need no import: `Option`, `Result`, `Vec`, `new_vec`, `Map`, `new_map`, `Set`, `new_set`, `StrBuf` and `new_strbuf`. `Some(x)`, `None`, `Ok(x)` and `Err(e)` are short for `Option.Some(x)`, `Option.None`, `Result.Ok(x)` and `Result.Err(e)`, also in patterns. A name that the module declares or imports itself comes first.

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
libs = ["z"]             # passed as -lz (or raw -L... / -Wl,... flags)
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

- Every field of an ordinary QED struct (`int`, `float`, `bool`, `u8`, `str`, `ptr`, `*T`) occupies an **8-byte slot** in declaration order (`int64_t`, `double`, pointers in C). Do not mirror QED slices (`T[]`) directly in C structs — pass `slice.ptr` and `slice.len` instead. For a C struct with smaller fields use `extern struct`.
- An `i32` parameter or result of an `extern fn` also takes and gives an `int`, without a cast: the low 32 bits are passed, a result is sign-extended. The other narrow types need matching values. As a function value, an `extern fn` with `i32` parameters has the type `fn(int) -> ...`. `bool` and `u8` results use the low byte of the C result.
- An enum without payloads in the signature of an `extern fn` or of a callback is an `int` of C, 32 bits, as C enums are. A result may be a number that is none of the variants: a `match` without `_` on such an enum is checked at run time and is `E0319` under `--strict`. An enum with a variant outside of 32 bits is `E0301`; declare `u32` or `int` and cast. For a C enum with a type of its own (`enum E : uint8_t`), declare that type. Memory is different: an enum in a `Mode[]`, behind a `*Mode` or in an ordinary struct takes 8 bytes, so read C enums there as `i32`.
- The names of C math functions (`sqrt`, `round`, `exp`, ...) belong to the C library. The C backend lets the compiler replace such a call with its own code, so give your own functions other names.
- Link `.c` files and libraries on the CLI (`qedc run main.qed helper.c -lz -framework Foundation`) or permanently via `[build]` in `qed.toml`. They are compiled with `-O2` and [cached](#native-files-and-the-object-cache). Under `--safe`, linked `.c` files are compiled with `-fvisibility=hidden` and stripped.

#### Structs with the Layout of C

An `extern struct` is laid out as the C compiler does it: every field has its C size, alignment and padding. Use it for vertices, colors and the structs of a C library:

```qed
extern struct Vec2 { x: f32; y: f32; }                    // 8 bytes
extern struct Color { r: u8; g: u8; b: u8; a: u8; }       // 4 bytes
extern struct Vertex { at: Vec2; color: Color; }          // 12 bytes

extern fn upload(data: *Vertex, bytes: int) -> void;      // void upload(const Vertex *data, int64_t bytes)
extern fn mix(a: Color, b: Color, t: f32) -> Color;       // by value

fn send(vertices: Vertex[]) {
    upload(vertices.ptr, vertices.len * size_of<Vertex>());
}
```

- Fields: `u8`, `i8`, `i16`, `u16`, `i32`, `u32`, `int` (`int64_t`), `u64` (`uint64_t`), `f32`, `float` (`double`), `bool` (C `bool`, 1 byte), `str` (`const char *`), `ptr`, `*T` and other `extern struct`s. Write a C enum as `i32` and a C function pointer as `ptr` (only C can fill it: a QED function cannot be cast to `ptr`). `own` fields, slices, QED enums and ordinary structs are an error (`E0301`).
- C's `float m[4]` is `m: f32[4];`, see [below](#inline-arrays). There are no bit fields, unions or packed structs.
- In QED it is a struct like any other: `new`, `Vec<Color>`, `Color[]`, generics (`extern struct Pair<T> { a: T; b: T; }`), printing and `==`. `Color[]` is one block of 4-byte elements.
- An `extern fn` or a C callback takes and returns it by pointer or by value. By value needs the C backend, which is the default; `--safe` and `--backend asm` report `E0328`. Pass a pointer there.
- `size_of<T>()` is the size of one element of a `T[]`, and C's `sizeof` for an `extern struct`. It is an `int` known at compile time. A `bool` outside of an `extern struct` takes 8 bytes.

##### Inline Arrays

A field `data: u8[16];` of an `extern struct` is C's `uint8_t data[16]`: the elements lie inside of the struct. A type without a number, `u8[]`, is always a slice, which is a pointer and a length.

```qed
extern struct Point { x: i32; y: i32; }
extern struct Header { kind: u8; name: u8[7]; size: int; corners: Point[2]; }     // 32 bytes

fn main() {
    let h = Header { kind: 1, name: [0; 7], size: 4, corners: [Point { x: 0, y: 0 }, Point { x: 8, y: 6 }] };
    h.name[0] = 'q';
    h.corners[1].x += 2;
    for i in 0..h.name.len { print(h.name[i], ""); }      // 113 0 0 0 0 0 0
    println(h.corners);                                   // [Point { x: 0, y: 0 }, Point { x: 10, y: 6 }]
}
```

- Every index is checked, like that of a slice: proven, refuted with an error (`E0402`), or checked at run time. `h.name.len` is a constant that the prover knows. It does not know what an element holds after a write, so check that with `if` or `assert`.
- The length is a number from 1 to 4096, not a `const`. Such a type stands only in a field of an `extern struct`; elsewhere it is `E0235`. For rows of rows, put the inner array into a struct.
- Elements: all number types, and `extern struct`s that hold only numbers and arrays. `str`, `ptr` and `*T` in an array are an error (`E0301`), because the ownership rules could not follow them. Write `u8` for C's `bool` and `i32` for an enum.
- A list with exactly as many values fills it, and `[0; 7]` repeats a number, a name or a struct of these. `[value; count]` makes a slice where no array is expected.
- An array is a value: `let copy = h.name;` copies it, `==` compares all elements, and `for x in h.name` goes over a copy. `h.name[..]` and `h.name[1..4]` copy into a new slice, which has the methods of slices.
- `h.name.ptr` is the address of the first element, for C: `fill(h.name.ptr, h.name.len)`. An index into it is not checked.

**Variadic C functions** end their parameter list with `...`:

```qed
extern fn snprintf(buf: ptr, size: int, fmt: str, ...) -> i32;

let text = make u8[64];
snprintf(text.ptr as ptr, text.len, "%lld items, %.2f kg, %s", 3, 1.5, "ok");
```

- Behind `...` you may pass numbers, enums without payloads, strings, pointers and functions. Integers and enums travel as 64 bits, so format them with `%lld`; `%d` and other `int` readers see the low half. Slices and structs are rejected (`E0301`).
- `...` is required. Apple ARM64 passes these arguments on the stack, so a fixed parameter list would send garbage. Known C variadics (`printf` and `scanf` families, `open`, `fcntl`, `ioctl`, `execl`, `curl_easy_setopt` and others) are rejected without it (`E0323`).
- A function value cannot hold a variadic function.

**Callbacks** are parameters with a function type. C calls the QED function directly:

```qed
extern fn qsort(base: ptr, count: int, size: int, compare: fn(ptr, ptr) -> i32);

fn ascending(a: ptr, b: ptr) -> int {
    let x = a as *int; let y = b as *int;
    if x[0] < y[0] { return -1; }
    if x[0] > y[0] { return 1; }
    return 0;
}
```

- Where a callback has `i32`, the QED function may use `i32` or `int`.
- For a callback with `i32`, `u8`, `bool`, enum or other narrow parameters, pass the function by its name, also behind `...`. C leaves the upper bits of such parameters undefined and the compiler adds an adapter that clears them. Other callbacks may also come from a variable.
- A function can also reach C in memory: in a field, an array or a `Vec`, passed as `*T`, as `ptr` or behind `...`. There is no adapter for it, so one with narrow or enum parameters is an error there (`E0301`). Use `int` or `ptr` for its parameters. Narrow results are fine.
- `null` is a valid argument for a callback parameter. Slices, functions and ordinary structs cannot be parameters of a callback; an `extern struct` can, by value with the C backend and by pointer with every backend.
- A callback may run on another thread. The compiler checks threads that `std/thread` starts, not those that C code starts: a callback that C calls from another thread needs its own protection.

---

## 12. Standard Library (`std/`)

| Module | Exact Signatures & Constants |
| :--- | :--- |
| **`std/math`** | Constants `PI`, `TAU`, `E`, `SQRT2`, `MAX_INT`, `MIN_INT`, `MAX_FLOAT`. From libm: `sqrt`, `cbrt`, `hypot(x, y)`, `pow(x, y)`, `exp`, `exp2`, `expm1`, `log`, `log2`, `log10`, `log1p`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2(y, x)`, `sinh`, `cosh`, `tanh`, `fabs`, `floor`, `ceil`, `trunc`, `round`, `fmod(x, y)`, `copysign(x, sign)`. Floats: `min_f`, `max_f`, `clamp_f(x, lo, hi)`, `sign_f`, `lerp(a, b, t)`, `is_nan`, `is_inf`, `is_finite`, `radians`, `degrees`. Integers: `abs_i`, `min_i`, `max_i`, `clamp_i(x, lo, hi)`, `sign_i`, `floor_div(a, b)` and `floor_mod(a, b)` *(round down, `b > 0`)*, `sqrt_i(n)`, `gcd(a, b)`, `lcm(a, b)`, `pow_i(base, exponent)`. `lcm` and `pow_i` stop the program on overflow. |
| **`std/option`** | `enum Option<T> { None, Some(T) }` with `is_some()`, `is_none()`, `get_or(fallback)` *(reads the payload)*, `unwrap_or(own fallback)` *(gives it away)*, and `unwrap()` / `expect(message)`, which give it away and [panic](#built-in-functions) for `None` |
| **`std/result`** | `enum Result<T, E> { Ok(T), Err(E) }` with `is_ok()`, `is_err()`, `get_or(fallback)`, `unwrap_or(own fallback)`, and `unwrap()` / `expect(message)`, which panic with the text of the error; also for `Result<void, E>` |
| **`std/bytes`** | [Binary data](#binary-data) on `u8[]` with `from_str`, `to_str`, `from_hex`, `to_hex`, `slice`, `concat`, `equals`, `compare`, `compare_range`, `copy_range`, `read_file` and `write_file`. |
| **`std/map`** | [Hash maps](#hash-maps) `Map<K, V>` in insertion order: `new_map<K, V>()`, `map_with_capacity<K, V>(n)`, `insert`, `get`, `get_or`, `at`, `contains`, `remove`, `take`, `remove_at`, `find`, `entry`, `first`, `next`, `key_at`, `value_at`, `set_at`, `len`, `is_empty`, `clear`, and `add<K>`, `keys<K, V>`, `values<K, V>`. |
| **`std/set`** | `Set<T>` in insertion order, backed by `Map<T, bool>`: `new_set<T>()`, `set_with_capacity<T>(n)`, `insert(own k) -> bool`, `contains(k)`, `remove(k) -> bool`, `len`, `is_empty()`, `clear()`, `first()`, `next(i)`, `item_at(i)`, `remove_at(i)` *(borrowed)*, `items<T>(s) -> *Vec<T>` *(copies)*. |
| **`std/str`** | [Text functions](#text) on UTF-8 bytes: `len`, `is_empty`, `equals`, `compare`, `bytes`, `byte_at`, `starts_with`, `ends_with`, `contains`, `count`, `find`, `find_from`, `rfind`, `slice`, `concat`, `repeat`, `replace`, `trim`, `trim_start`, `trim_end`, `upper`, `lower`, `split`, `lines`, `words`, `join`, `join_slice`, `to_int`, `to_float`, `parse_int`, `parse_u64`, `parse_float` |
| **`std/strbuf`** | `StrBuf`, `new_strbuf()`, `strbuf_with_capacity(bytes)` build text in linear time: `append(s)`, `append_byte(b)`, `append_int(n)`, `append_u64(n)`, `append_float(x)` *(shortest exact text)*, `append_bytes(u8[])`, `append_slice(s, start, end)` *(clamped like `str.slice`)*, `slice(start, end) -> str` *(clamped copy)*, `find(needle, from) -> int` *(or `-1`)*, `len`, `is_empty()`, `reserve(extra)`, `truncate(n)`, `clear()`, `to_str()` *(copy)*, `finish() -> str` *(takes the builder, copies nothing)*. Prefer it to `s = s + piece` in a loop. |
| **`std/list`** | For a slice: `each<T>(items, f: closure(T) -> void)`, `map<T, U>(items, f: closure(T) -> U) -> *Vec<U>`, `filter<T>(items, f: closure(T) -> bool) -> *Vec<T>` *(copies of the elements)*, `fold<T, U>(items, start: U, f: closure(U, T) -> U) -> U`, `find_index<T>` *(or `-1`)*, `any<T>`, `all<T>`, `count<T>`. The same for a `Vec` with the ending `_vec`. As methods they need no import. The function must not change the length of the list. |
| **`std/sort`** | `sort<T>(items: T[])` for numbers of every type *(linear time, `NaN` last)*, `sort_by<T>(items, compare: closure(T, T) -> int)` *(stable, O(n log n) at worst)*, `sort_by_key<T, K>(items, key: closure(T) -> K)` *(by a number of each element)*, `reverse<T>`, `is_sorted<T>`, `min<T>`, `max<T>` *(skip `NaN`)*, `lower_bound<T>(sorted, x)`, `binary_search<T>(sorted, x)` *(first match or `-1`)*. For a `Vec`: `sort_vec<T>`, `sort_vec_by<T>`, `sort_vec_by_key<T, K>`, `sort_strings(*Vec<str>)`, `lower_bound_vec<T>`, `binary_search_vec<T>`, `min_vec<T>`, `max_vec<T>`. The comparator returns a negative, zero or positive `int`. Sorting allocates a buffer of the same length. |
| **`std/fmt`** | `number(x: float)` *(shortest text that reads back to the same value: `0.1`, `1e+300`)*, `fixed(x, decimals)` *(correctly rounded)*, `hex(n)`, `binary(n)` *(64-bit pattern)*, `thousands(n)`, `zero_pad(n, width)`, `pad_left(s, width, fill)`, `pad_right(s, width, fill)`. Widths count characters, `fill` is a byte such as `' '`. All return owned strings. |
| **`std/path`** | `join(base, child)`, `basename(p)`, `dirname(p)`, `ext(p)` return owned strings. `is_absolute(p)` returns a boolean. |
| **`std/time`** | `unix()`, `unix_ms()`, `monotonic_ms()`, `sleep_ms(ms)`, `iso_utc(seconds)`. |
| **`std/thread`** | [Threads](#threads): `spawn`, `start`, `join`, `*Mutex<T>`, `*Channel<T>`, `*AtomicInt`, `parallel_for`, `parallel_map`, `cpu_count() -> int` |
| **`std/random`** | `range(start, end)`, `unit()`, `choice<T>(items)`. |
| **`std/fs`** | [Directory operations and copying](#files-paths-time-and-random-selection), `exists(path: str) -> bool`, `read_file(path: str) -> str` *(owned, `""` on error)*, `try_read_file(path: str) -> Result<str, IoError>`, `write_file(path: str, content: str) -> bool`, `append_file(path: str, content: str) -> bool`, `try_write_file` and `try_append_file` `-> Result<int, WriteError>` *(bytes written, or `NotFound`, `Denied`, `NoSpace`, `Failed`)*, plus C wrappers: `fopen(path: str, mode: str) -> ptr`, `fclose(file: ptr) -> i32`, `fseek(file: ptr, offset: int, whence: i32) -> i32`, `ftell(file: ptr) -> int`, `fread(buf: ptr, size: int, count: int, file: ptr) -> int`, `fwrite(buf: ptr, size: int, count: int, file: ptr) -> int`. The read functions accept pipes and devices such as `/dev/stdin`. |
| **`std/os`** | [Programs and environment](#programs-and-environment): `args() -> *Vec<str>`, `env(name: str) -> Option<str>`, `getenv_or(name: str, fallback: str) -> str`, `set_env(name: str, value: str) -> bool`, `unset_env(name: str) -> bool`, `cwd() -> str`, `set_cwd(path: str) -> bool`, `run(command: str[]) -> Result<*Output, RunError>`, `run_vec(command: *Vec<str>, input: str) -> Result<*Output, RunError>`, `exit(code: int)`, `unix_time() -> int`, [`catch_stop() -> bool`, `stop_requested() -> bool`](#stopping-a-program) |
| **`std/io`** | [Streams](#streams): `next_line() -> Option<str>`, `read_all() -> str`, `read_all_bytes() -> u8[]`, `read_line(max_len: int) -> str`, `write(s)`, `write_byte(b: u8)`, `flush() -> bool`, `eprint(s)`, `eprintln(s)`, `Reader` from `open(path)`, `Writer` from `stdout()`, `create(path)` and `append(path)`. |
| **`std/url`** | `encode(s: str) -> str` (component encoding, uppercase `%HH` over UTF-8 bytes, unreserved `A-Za-z0-9-._~`), `decode(s: str) -> Result<str, DecodeError>` (strict percent/UTF-8/NUL/NUL-free checks, `+` stays plus), `param(base: str, name: str, value: str) -> str` (appends `name=value` before `#`, respecting existing `?`/`&`) |
| **`std/utf8`** | internal shared validator: `is_valid(p: *u8, n: int) -> bool` (strict RFC 3629 UTF-8 validation) |
| **`std/json`** | [Reading and writing JSON](#json): `parse(text: str) -> *Document`, getters by JSON Pointer path or by node, `quote(text: str) -> str`, and `new_writer() -> *Writer`. |
| **`std/tcp`** | [Servers and clients over TCP](#tcp-connections): `listen(host, port)`, `connect(host, port, timeout_ms)`, `Listener`, `Conn`, `NetError`. No libcurl needed. |
| **`std/tls`** | [TLS for connections of `std/tcp`](#tls): `tls_client()`, `tls_client_with(roots)`, `tls_server(chain, key)`. Needs OpenSSL 3 or later. |
| **`std/net`** | [Binary HTTP and file transfers](#binary-http) plus text requests with `Response { status: int; own body: str; error: str; own headers: str; }` with `ok() -> bool` and `header(name: str) -> str` (case-insensitive, last value trimmed, missing => empty owned string); `get(url: str) -> *Response`, `post_json(url: str, body: str) -> *Response` (10 s timeout, `Content-Type: application/json`), `request(method: str, url: str, headers: str[], body: str, timeout_ms: int) -> *Response`. Methods: `GET`, `HEAD`, `POST`, `PUT`, `PATCH`, `DELETE`; HTTP/HTTPS only; no redirect following; 4 MiB in-memory response and 64 KiB header limits; stable error strings `invalid_argument`, `invalid_url`, `invalid_header`, `timeout`, `tls`, `too_large`, `invalid_text`, `network`. `invalid_url` covers malformed schemes/hosts/brackets and invalid ports (including libcurl `CURLE_URL_MALFORMAT`); TLS error classification uses named libcurl `CURLE_SSL*`/`CURLE_PEER_FAILED_VERIFICATION` constants. Uses the system libcurl through a small built-in C adapter; programs resolving the canonical `std/net` are linked with `-lcurl` automatically (no manual C file/flag). `QED_NET_CA_FILE` optionally selects a local CA file for TLS; certificate and hostname verification stay enabled. |
| **`std/vec`** | `struct Vec<T> { own data: *T; len: int; cap: int; }`, `new_vec<T>()`, `with_capacity<T>(n)`, `from_slice<T>(items: T[])` *(copies strings)*, `extend_slice<T>(v, items)`, `index_of<T>(v, x) -> int`, `contains<T>(v, x) -> bool`. Methods: `push(own x)`, `get(i)` or `v[i]`, `set(i, own x)` or `v[i] = x`, `check_index(i)` *(returns `i`, requires it in range)*, `first()`, `last()`, `pop()`, `insert(i, own x)`, `remove(i)` *(keeps the order)*, `swap_remove(i)` *(O(1))*, `swap(i, j)`, `reverse()`, `extend(own other: *Vec<T>)`, `reserve(extra)`, `truncate(n)`, `is_empty()`, `clear()` |

**libcurl dependency for `std/net`:** linking a program that resolves the standard `std/net` module requires system libcurl development headers (`curl/curl.h`) and library (`-lcurl`): supplied by the macOS SDK/Xcode Command Line Tools on macOS, `libcurl4-openssl-dev` / `libcurl-devel` on Linux, and the matching MinGW-w64 libcurl package on Windows. `qedc verify`/`qedc asm` and programs that do not use `std/net` never require libcurl. Missing headers/library produce `E0502` with a platform hint. DNS resolution and TLS trust use the platform libcurl backend; certificate and hostname verification are always enabled (no insecure/downgrade switch, no localhost exception). `QED_NET_CA_FILE` may point at an explicit CA file via `CURLOPT_CAINFO`; an explicitly set but unreadable file reports `tls`. The system trust store is never modified. DNS behavior/timeouts follow the linked libcurl build and system resolver.

### Text

`std/str` works on byte offsets. Everything below can be called as a method without the import: `s.find("x")` is `str.find(s, "x")`. Case and whitespace rules cover ASCII and leave other UTF-8 bytes unchanged. Every returned string is an owned copy.

- `find`, `find_from(s, needle, from)` and `rfind` return an offset or `-1`. `compare(a, b)` returns `-1`, `0` or `1` in byte order.
- `slice(s, start, end)` clamps its offsets, and a `start` past the end gives `""`. A `str` has no stored length, so `slice` and `find_from` read the text from its beginning up to the offset. In a loop over a large text use `split`, `lines` or `words`, or load the text into a `StrBuf`: its `slice(start, end)` and `find(needle, from)` know the length and go straight to the offset.
- `split(s, sep)` keeps empty pieces, and an empty `sep` gives the whole text. `lines(s)` drops `\n` and `\r\n` and adds no empty line after a final line break. `words(s)` splits at runs of whitespace. All three return `*Vec<str>`.
- `join(parts, sep)` takes a `*Vec<str>`, `join_slice(parts, sep)` takes a `str[]`.
- `parse_int`, `parse_u64` and `parse_float` accept a whole decimal number or return `ParseError.Empty`, `Invalid` or `Overflow`. `to_int` and `to_float` stop at the first unexpected byte, like C.

### TCP connections

`std/tcp` opens connections in both directions. A complete HTTP server built on it is in [`examples/server`](examples/server/README.md).

```qed
import std.tcp { listen, Listener, NetError };

fn answer_one(l: *Listener) -> Result<void, NetError> {
    let c = l.accept()?;
    c.set_deadline(5000);              // for all reads and writes from here on together
    let buf = make u8[1024];
    let n = c.read(buf)?;              // 0 is the end: the other side sends no more
    c.write_bytes(buf[..n])?;
    return Ok;                         // `c` is closed here
}

match listen("127.0.0.1", 8080) {
    Ok(l) => { let _ = answer_one(l); }
    Err(e) => println("cannot listen:", e),
}
```

- `listen(host, port)`: port `0` lets the system choose one, `l.port()` tells which. The host `""` means every address of the machine. `l.accept_for(ms)` gives `Err(Timeout)` if nobody comes, which leaves time to look at something else.
- `connect(host, port, timeout_ms)` tries every address of the name. The timeout does not cover the name lookup.
- `c.read(buf)` waits for at least one byte and may return fewer than fit. `c.read_at(buf, start)` fills the rest of a buffer. `c.write(text)`, `c.write_bytes(data)` and `c.write_buf(builder)` send everything or fail.
- **Set a deadline.** Without one a client that stays silent holds the thread forever. `set_deadline(ms)` counts from the call, so a client that sends one byte per second does not get around it. `clear_deadline()` removes it.
- `c.wait_readable(ms)` tells if there is something to read. `c.finish()` ends only the direction of writing. `c.peer()` is the address of the other side.
- `NetError` is `Timeout`, `Closed`, `Refused`, `InUse`, `Denied`, `NotFound` or `Failed`. A broken connection is an error and never ends the program with a signal.
- A `Listener` or a `Conn` closes itself when its owner drops it, like the handles of `std/thread`, and may move to another thread. `close()` does it earlier. One connection is for one thread at a time, and `clone()` is an error (`E0317`).
- For encrypted connections see [TLS](#tls).
- `c.try_read(buf, start)` and `c.try_write_buf(builder, start)` never wait. The first gives `Ok(None)` if nothing has come yet, the second tells how many bytes it took, `0` if there is no room now. The deadline holds for them as well.
- When the output goes to a file or a pipe, `println` collects it. Call `io.flush()` before waiting for clients, or a log shows nothing until the program ends.

#### Many connections

A thread for each connection is enough for a few hundred clients. For more, a `Waiter<T>` keeps the connections that have nothing to do, each with a value of your own, and gives one back when it can go on. A few threads then serve thousands of clients, and a slow one holds none of them.

```qed
import std.tcp { listen, new_waiter, Waiter, Event };
import std.thread { start };

fn main() {
    let l = listen("127.0.0.1", 8080).unwrap();
    let w: *Waiter<int> = new_waiter();              // here the value counts the bytes
    for i in 0..4 {
        let mine = w.clone();
        start(move fn() {
            let buf = make u8[4096];
            while let Some(p) = mine.next() {
                if p.event != Event.Ready { continue; }              // too late: closed here
                let Ok(got) = p.conn.try_read(buf, 0) else { continue; };
                let n = got.unwrap_or(0);
                if got.is_some() && n == 0 { println(p.value); continue; }   // the end
                if let Err(e) = p.conn.write_bytes(buf[..n]) { continue; }
                p.conn.set_deadline(30000);
                mine.park_read(move p.conn, p.value + n);
            }
        });
    }
    loop {
        if let Ok(c) = l.accept() {
            c.set_deadline(30000);
            w.park_read(c, 0);
        }
    }
}
```

- `park_read(conn, value)` and `park_write(conn, value)` take both away. `next()` gives a `*Parked<T>` with `conn`, `value` and `event`: `Ready`, `TimedOut` when the deadline of the connection is over, or `Stopped`. Each connection comes back once, to one thread. Take the parts out with `move p.conn` to park them again. What you do not take is closed with `p`.
- `Ready` also means that the other side is gone. The next read or write tells. `try_read` may still give `None`, so be ready to park again.
- Without a deadline a silent client stays forever. The waiter needs no thread to watch the time.
- After `close()` every connection comes back as `Stopped`, also those that are parked later, and then `next()` gives `None`. `next_for(ms)` gives `None` as well if nothing happens in time. `len()` counts what is parked.
- The value goes to another thread, so it has to own all it leads to, as with `Channel.send` (`E0420`).
- `new_waiter()` raises the limit of open files of the program to what the system allows. Above that, `accept` gives `Err(Failed)`.
- Linux uses `epoll` and macOS `kqueue`. On Windows one thread looks at all connections with `WSAPoll`, so each round costs more the more connections there are.
- `write_bytes` in the example waits for a client that does not read, at most until the deadline. [`examples/server`](examples/server/README.md) shows how to park such a client too.

#### TLS

`std/tls` encrypts connections with OpenSSL. The result is a `Conn` like any other: reading, writing, deadlines and `Waiter` work the same.

```qed
import std.tls { tls_client };

fn main() {
    let client = tls_client().unwrap();
    match client.connect("example.com", 443, 5000) {
        Ok(c) => {
            c.set_deadline(5000);
            c.write("GET / HTTP/1.1\r\nHost: example.com\r\nConnection: close\r\n\r\n").unwrap();
            let buf = make u8[1024];
            println(c.read(buf));
        }
        Err(why) => println(why),      // such as "the certificate is not trusted: hostname mismatch"
    }
}
```

A server reads its certificate once and turns TLS on for each connection it accepts:

```qed
import std.tcp { listen };
import std.tls { tls_server };

fn main() {
    let tls = tls_server("chain.pem", "key.pem").unwrap();
    let l = listen("", 8443).unwrap();
    loop {
        let Ok(c) = l.accept() else { continue; };
        c.set_deadline(5000);
        if tls.secure(c).is_err() { continue; }
        let _ = c.write("hello\n");
    }
}
```

- **A client always checks** that a trusted authority signed the certificate and that it is for this host. There is no way to turn that off. `tls_client()` trusts what the system trusts. For a certificate of your own use `tls_client_with("ca.pem")`, which trusts only the certificates in that file. Without a file, so for `null`, it is an `Err`.
- `connect` finishes the handshake within its timeout. `secure` does not wait: the handshake happens with the first reads and writes and falls under the deadline of the connection. If it goes wrong, that read or write gives an error.
- A dot at the end of the host (`example.com.`) is for the search of the address only. The certificate is checked for the name without it.
- TLS 1.2 is the oldest version. `tls_server` takes PEM files, the certificate of the server first. The key must not have a password.
- `Ok(0)` from `read` means that the other side said it is done. If the connection just ends, the answer may have been cut, and `read` gives `Err(Closed)`. Some servers never say goodbye: then rely on the length that the protocol tells.
- After `try_write_buf` gave `0`, go on with the same bytes. Also `try_read` may have to send, and a write may have to receive. `park_read` and `park_write` know what to wait for.
- `clone()` of the settings gives another thread its own handle.
- There are no client certificates, no ALPN (so no HTTP/2) and no choice of certificates by host name. A server sends no TLS 1.3 session tickets, so each new TLS 1.3 connection does the full handshake; in return, what a client wrote just before it closed is not lost.
- **OpenSSL 3 or later is needed only by programs that import `std/tls`.** Linux: `libssl-dev` or `openssl-devel`. Windows: the OpenSSL package of MinGW-w64, for example `mingw-w64-ucrt-x86_64-openssl`; it trusts the certificates of Windows. macOS has no headers for its own TLS library, so there it is `brew install openssl`, which brings its own list of authorities. The compiler takes the first of `openssl@4`, `openssl@3` and `openssl` that Homebrew has. Without OpenSSL the build ends with `E0502` and says what to install. The programs load it when they start, so the computer that runs them needs it too.

### Stopping a program

Ctrl+C and `SIGTERM` end a program at once. After `os.catch_stop()` they only set a flag, and the program finishes its work:

```qed
os.catch_stop();
while !os.stop_requested() { serve_next(); }
println("bye");
```

Calls that wait do not end early, so give them a timeout. A second signal ends the program at once. On Windows this covers Ctrl+C, Ctrl+Break and closing the console.

### Hash maps

Keys can be whole numbers of any size, `bool`, `str`, enums, and structs of these, compared by content:

```qed
struct Cell { x: int; y: int; }
let seen: *Map<Cell, str> = new_map();
seen[Cell { x: 3, y: 4 }] = "start";
```

A type with its own `equals` also needs `fn hash(self) -> int`, which must return the same number for equal values. A `float`, a slice or a pointer in a key is `E0301`. The map owns its keys: write `m[key.clone()] = v` if you need a key with owned fields again.

```qed
import std.map as map;

let counts = new_map<str, int>();
for w in words { map.add<str>(counts, w, 1); }

for (let i = counts.first(); i >= 0; i = counts.next(i)) {
    println(counts.key_at(i), counts.value_at(i));
}
```

- `insert(own k, own v)` returns `true` for a new key. `entry(k, own v)` returns the position of `k` and adds `v` first when the key is missing.
- `get(k) -> Option<V>` and `get_or(k, fallback)` return a copy of numbers, plain structs and `str`. A `*T`, a `T[]` and an enum that holds one or a `str` keep one owner, the map: both calls lend the value, and using it after the map has changed is `E0406`. `map.values` cannot copy such values and is `E0406`.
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
- `text`, `text_at` and `key` return owned strings. `integer` accepts whole numbers that fit in `int`, and gives the fallback for a `u64` above that; send such a number as text and read it with `parse_u64()`. `number` returns the nearest `float`, and the fallback when the value is too large. `\u0000` is refused, because `str` cannot hold it.
- A `Writer` has `begin_object`, `end_object`, `begin_array`, `end_array`, `key(name)`, `text(s)`, `integer(n)`, `unsigned(n)` for a `u64`, `number(x)`, `boolean(b)`, `null_value()`, `raw(json)` and `to_str()`. It places the commas and escapes strings. Infinity and NaN become `null`. Closing what was opened is up to you.
- `quote(text)` returns one string in quotes.

### Streams

`std/io` shares the buffers of C stdio, so it mixes with `println` and C code. Lines may have any length and come without `\n` or `\r\n`.

```qed
import std.io;

while true {
    match io.next_line() {
        Some(line) => println(line.len),
        None => break, // end of the input
    }
}

let made = io.create("table.txt");
match move made {
    Ok(out) => {
        for i in 0..1000 { out.write_int(i); out.write("\n"); }
        if !out.close() { io.eprintln("cannot write table.txt"); }
    }
    Err(e) => { io.eprintln("cannot create table.txt"); }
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

match os.run(["git", "status", "--short"]) {
    Ok(done) => println(done.status, done.out),
    Err(e) => println("git cannot be started"),
}
```

- `os.run(command)` starts the program named by the first string with the others as its arguments, waits for it and returns an `Output` with `status`, `out`, `err` and `ok()`. There is no shell, so spaces and quotes in arguments need no care. Use `["sh", "-c", text]` when you want one. `os.run_vec(command, input)` takes a `*Vec<str>` and passes `input` to the program's stdin, which is empty otherwise.
- `status` is the exit code, or 128 plus the signal number when a signal ended the program. `ok()` means 0. A failed start gives `NotFound`, `Denied` or `Failed`. `out` and `err` end at the first NUL byte. On Windows `.bat` and `.cmd` files give `Denied`, because `cmd.exe` would read the arguments as commands.
- `os.args()` returns the arguments without the program name. `os.env(name)` copies a variable. `os.getenv_or(name, fallback)` does the same with a value for a missing one.

### Threads

```qed
import std.thread { spawn, start, new_mutex, new_channel, parallel_map, Channel };
import std.option { Option };

fn main() {
    let out: *Channel<str> = new_channel(8);
    let total = new_mutex(0);
    let (to, sum) = (out.clone(), total.clone());
    let task = start(move fn() {
        sum.lock().value += 7;
        to.send("job " + "7");
    });
    task.join();
    match out.recv() { Some(text) => { println(text, total.lock().value); } None => {} }

    let word = "four";
    println(spawn(move fn() -> int { return word.len; }).join());

    let factor = 3;
    println(parallel_map(4, 0, fn(shared: int, i: int) -> int => i % 10 * factor).len);
}
```

- `spawn(move fn() -> R { ... })` runs a [closure](#closures) in a new thread and returns a `*Thread<R>`. `join()` waits, returns the result and ends the handle. `start` does the same for a closure without a result and returns a `*Task`. The thread takes what the closure uses: using it afterwards is `E0406`, so `clone()` a handle first.
- `spawn_with(f, value)` and `start_with(f, value)` run `f(value)` instead. The value is given to the thread.
- A handle that ends without `join()` lets its thread go on alone. The program ends when `main` returns, whatever its threads are doing, so join those whose work matters.
- A failed check in any thread (`assert`, division by zero, a bound) prints its message to standard error and ends the whole program with code 1. There is no result to hand to `join`. [`attempt`](#work-that-may-fail) contains a failure instead.
- `new_mutex(value)` takes a value. `lock()` waits and returns a guard; read and change `guard.value`. The lock opens at `guard.unlock()` or when the guard goes out of scope, also on an early `return`. A guard without a name (`m.lock().value += 1`) lives until the end of its statement, or as long as a variable points into the value: after `let s = m.lock().value;` with a text the lock stays closed, so write `m.lock().value.clone()`. Two such guards in one statement lock twice. Locking twice in one thread is a failed check instead of waiting forever.
- `move guard.value` takes the value out and leaves `null` for the next holder of the lock, so store a new value before the lock opens.
- `new_atomic(n)` is an `*AtomicInt` with `load()`, `store(n)`, `add(n)` *(returns the new value)*, `swap(n)` *(returns the old value)* and `compare_swap(old, n) -> bool`.
- `new_channel(capacity)` is a queue. `send(value) -> bool` waits for room and gives `false` once the channel is closed; `recv() -> Option<T>` waits for a value and gives `None` when the channel is closed and empty; `try_recv()` never waits; `close()` and `len()`. A channel does not close by itself when its senders end, so call `close()`, or `recv()` waits until the program ends as a [deadlock](#deadlocks).
- `clone()` on a mutex, a channel or an atomic number makes a second handle for the same thing. The value inside ends with the last handle.
- `parallel_for(count, shared, body)` calls `body(shared, i)` for every `i` from 0 to `count` on all processors and returns when all are done. `parallel_map` also collects the results in order in a `*Vec<R>`. `shared` is only borrowed, and `body` may be a closure that reads variables around it. The prover does not know the range of `i` inside `body`, so check it there.
- Each `print` call of a thread comes out as a whole. The working directory and the environment belong to the whole program; `std/os` may be used from any thread, but C libraries that read the environment themselves may not expect a change.

#### Deadlocks

Threads that can never go on end the program with code 1 and a message on standard error that names the places. If work inside of [`attempt`](#work-that-may-fail) takes part, only that work fails:

```text
RUNTIME CONTRACT VIOLATION: deadlock: these wait for each other
  main.qed:21: lock() waits for the Mutex locked at main.qed:13
  main.qed:16: lock() waits for the Mutex locked at main.qed:18
```

- A circle of `lock()`, `join()` and parallel loops is found while other threads go on, however long it is. The message names at most 16 places. A channel is never part of a circle, because anybody with a handle could use it.
- `every thread waits` means that all threads of the program are in `lock()`, `send()`, `recv()`, `join()` or at the end of a parallel loop, and none of them can go on.
- The compiler puts the places in. A call cannot give one: `m.lock("here")` has too many arguments (`E0318`).
- There is no false alarm. A thread that sleeps, computes, reads a file, waits for a socket or runs C code counts as one that may still help. For the same reason only circles are found in a program that declares its own `extern` functions or links C files: C code may have threads that nobody counted.

#### Work that may fail

`attempt(work)` runs a closure on the same thread and returns a `Result<R, str>`. A failed check or a `panic` in it prints its message to standard error as always, but ends only the work:

```qed
import std.thread { attempt, new_mutex };
import std.result { Result };

fn answer(request: int) -> int { return 100 / request; }

fn main() {
    let served = new_mutex(0);
    for request in 0..3 {
        let count = served.clone();
        match attempt(move fn() -> int { count.lock().value += 1; return answer(request); }) {
            Ok(n) => { println("answer", n); }
            Err(why) => { println("failed:", why); } // failed: division by zero
        }
    }
    println(served.lock().value); // 3
}
```

- The text of the `Err` is the message of the check, or `panic`. The work has to return a value; `return true;` will do.
- Nothing is unwound. What the work owned when it failed stays allocated, a file or socket it held stays open, and no `defer` runs. The clones of handles that it held count as still in use. A thread that it started and did not join runs on, and about 20 KB of it stay allocated after its end. So `attempt` is for failures that are rare, not for control flow: return a `Result` where you expect one.
- The work gets only what nobody else can reach, like a thread: `E0420`, `E0421` and `E0422` apply to its captures, the variables of modules and its result. So nobody can meet a half changed value.
- A Mutex that the failed work held is poisoned. Its lock opens, but `lock()` is a failed check from then on. `is_poisoned()` asks, and `reset(value)` puts a new value in. To ask, it takes the lock for a moment: it waits while another thread holds the lock, and it is a failed check in the thread that holds it itself. The old value is lost without being looked at.
- A failure in the body of a parallel loop is a failure of the work that runs the loop, once all its threads are done.
- An `attempt` inside of another one ends alone.
- A [deadlock](#deadlocks) fails contained work too, if any of the work that waits for each other is contained: the one that began to wait last. It makes no difference which thread notices it. If one wait closes several circles, as the end of a parallel loop with several stuck threads does, one of each fails. The program ends only if none of the work in a circle is contained. Work that waits at the end of a parallel loop cannot give way itself, but the threads of its loop can. If a value or a lock arrives in the same moment, the work goes on.
- `os.exit`, a stack overflow, memory that runs out inside of the library and crashes in C code still end the program. So does reading or writing through a `null` pointer that no check looked at: the system stops the program, without a message of QED. Test with `== null` where a pointer may be missing.
- `E0423`: a program with `attempt` cannot give functions to its own C code, because a failure in a callback would skip the C code that called it. An object that holds a function counts as well.
- A call costs about 50 ns.

#### What the compiler checks

A program that it accepts has no data race between threads of this module, as long as raw `ptr` casts and C code keep their promises.

- `E0420`: a value that crosses to another thread owns all it leads to: numbers, `str`, slices, `Vec`, `Map`, structs with `own` fields, enums of these, and handles. A plain `*T` or `str` field, a `ptr`, a raw array of owners (`own *S` from `new`) or a guard cannot cross. A closure crosses if everything it captured does, so it needs `move`; a variable that it shares with the code around it cannot cross, not even inside another closure. A closure that is not written directly in the call counts as every closure of its type in the program.
- `E0421`: a function that may run in a thread does not use the variables of a module, also not through other functions, contracts or a function that C calls back. A call through a function value counts as a call of every function used as a value. Give the thread a copy, or a `clone()` of a handle that the variable holds; a parallel loop may borrow the variable as `shared`.
- `E0422`: the body of a parallel loop only reads `shared` and what it captured. It may use the handles in them and open the files they name. Calling a closure that changes its own captures is a change. The result of `parallel_map` or `spawn` cannot be a part of the argument or of a capture; return a copy. A string that the result owns is copied for you, as in `(i, job.name)` or `new Row { name: job.name }` with an `own name: str`, and a thread may give a part of its argument away with `return move job.items;`.
- The prover knows nothing about a value after `lock()`, `load()`, `recv()` or `len()` beyond its type, because another thread may have changed it.

### Binary data

`import bytes;` and `import std.bytes;` expose the same functions on ordinary `u8[]` buffers. All functions borrow their inputs. Each returned buffer or string owns its storage. Use `match` to inspect a result or `match move` to take ownership of its contents.

```qed
import bytes;
import result { Result };

fn main() -> int {
    let input = bytes.read_file("input.bin");
    match input {
        Ok(data) => {
            let hex = bytes.to_hex(data);
            println(data.len, hex);
            if !bytes.write_file("copy.bin", data) { return 2; }
        }
        Err(e) => { return 1; }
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
| `bytes.compare(a, b)` | Negative, zero or positive, as `memcmp`: bytes are unsigned, and a buffer comes before a longer one that starts with it. |
| `bytes.compare_range(a, b, at, count)` | Compares `a` with `count` bytes of `b` from `at` on, without a copy. Requires `0 <= at` and `at + count <= b.len`. |
| `bytes.copy_range(to, to_at, from, from_at, count)` | Copies `count` bytes between two buffers, or inside of one, also when the ranges overlap. Both ranges must lie inside. |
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

Run with `qedc test [file.qed] [--strict] [--safe] [--filter <text>]`. Test files do not require a `main` function. `qedc test` builds one native binary with the `test` blocks of all loaded modules and runs them in order. `--filter` picks the tests with that text in their names.

A test fails when an assertion or a contract stops it, when it crashes, or when it ends the program. The other tests still run, and the exit code is 1. `qedc test` writes what the tests print and their messages to standard output, in order:

```
[PASS] clamp bounds
ASSERTION FAILED (main.qed:8): upper clamp
[FAIL] clamp far away (main.qed:7)
Tests: 1 passed, 1 failed.
  clamp far away (main.qed:7)
```

---

## 14. CLI, Targets, Optimizer & `--safe` Hardening

### Commands

| Command | Description |
| :--- | :--- |
| `qedc new <name> [--lib]` | Create a new project directory with `qed.toml` and starter code |
| `qedc init [--lib]` | Initialize `qed.toml` in the current directory |
| `qedc run [file.qed] ... [-- <args...>]` | Verify, compile to a temp binary, execute with optional program args. The exit code is that of the program, or 128 plus the signal number when a signal stopped it. The program may be up to about 7% slower than one from `qedc build`, see [`--quick`](#flags): measure with `qedc build` |
| `qedc build [file.qed] ... [-o <out>]` | Verify, compile, and link a native binary (`build/<name>` in projects) |
| `qedc test [file.qed] ...` | Verify and run all `test "..."` blocks |
| `qedc verify [file.qed] [--strict] [--json] [--facts [file:]line]` | Run type checker, formal prover, and memory analyzer without linking. `--facts` shows what the prover knows in front of a line |
| `qedc asm [file.qed] [--target <t>]` | Print generated native assembly to stdout |
| `qedc runtime` | Print the C file that assembly from `qedc asm` links with when it prints values, formats strings or checks something at run time |
| `qedc spec` | Print compact LLM reference specification |

### Flags

- `--strict` — require a static proof for every obligation (no runtime fallback checks). `assert` [still runs](#hybrid-vs---strict-mode).
- `--filter <text>` — with `qedc test`: run only the tests whose names contain the text.
- `--json` — output structured JSON diagnostics / verification report. When tests fail, the last line is `{"ok":false,"tests":{"passed":1,"failed":[{"name":"...","file":"...","line":7}]}}`. The type checker reports the first error of every function, so `errors` may hold several.
- `--target <t>` — `arm64-macos` (`arm64`, `macos`), `x86_64-linux` (`x64`, `linux`), `x86_64-windows` (`win64`, `windows`, `x64-windows`).
- `--backend c|asm` — code generator. The default is `c`: `qedc` emits C and the system compiler optimizes it with `-O3`. `asm` is qedc's own assembly generator. It is always used for `--safe`, for another `--target` and for `qedc asm`. Both give the same results (see below).
- `--quick` — with `qedc build`: compile the C of every module on its own at `-O3`, as `qedc run` and `qedc test` always do. After an edit only the changed parts are compiled again, which is much faster in a large program: 784 ms instead of 2656 for examples/server. The first build with an empty cache can take longer, up to 3.5 times as long in our small benchmarks. The result behaves the same. It was up to 7% slower in our measurements, so measure the speed of a program with plain `qedc build`. It has no effect with `-g`, `--emit-asm` and the `asm` backend.
- `--no-opt` — no QED optimizer passes, and `-O0` with the C backend. The build is the fastest and the code maps directly to the source, which suits a debugger. Tail recursion is not turned into loops.
- `--keep-checks` — also leaves the runtime checks of proven facts in the program. It costs speed and is only useful to test the prover: such a check must never fail.
- `-g` — debug data with QED file names, lines and variable names for `lldb` or `gdb`. Best together with `--no-opt`. On macOS it also writes `<out>.dSYM`. Needs the C backend. Every object is freed with `free` as soon as it dies, so memory tools see it. Other builds keep the memory of small objects for the next ones.
- `--safe` — enable binary hardening: Control Flow Flattening + decoy blocks, 64-bit opaque predicates, MBA/XOR constant encoding, rolling-XOR runtime string encryption (strings inside constant arrays stay readable), internal symbol hiding + linker strip, stack frame zeroing on return, and heap zeroing before `free`.
- `--safe-seed <u64>` — deterministic PRNG seed for `--safe` builds (implies `--safe`).
- `--emit-asm <file.s>` — save the assembly of the program alongside `qedc build`. With the C backend this is what the C compiler generated.
- `-o <path>` — output binary path.
- `-l<lib>`, `-L<dir>`, `-Wl,<arg>`, `-framework <Name>` — linker flags.

### Code Generation

The meaning of a program does not depend on the backend, the target or the optimization level: integers wrap, shift counts are taken modulo 64, a `float` cast to `int` saturates and turns NaN into 0, operands are evaluated from left to right, floating-point operations are never fused, and a loop without an exit runs forever. A raw pointer may view memory as any type. Reading through an unproven null pointer faults and never removes a check; only a load whose result nobody uses may disappear.

Unless `--no-opt` is given, a function that ends in a call of itself (also `n + f(...)` and `n * f(...)` for `int`) runs as a loop and does not use up the stack, whatever its parameters are. Two functions that call each other may use a frame per call. How deep such a recursion gets before the stack is full depends on the build: `qedc run`, `qedc test` and `qedc build --quick` compile modules apart, so functions of two modules that call each other can run out of stack at a depth that plain `qedc build` still manages.

The C backend works with clang and gcc. It uses `clang` on macOS, `cc` on Linux and `gcc` (MinGW-w64) on Windows.

### Native Files and the Object Cache

`.c`, `.m`, `.mm`, `.cc`, `.cpp` and `.cxx` files, and the C parts of the standard library, are compiled with `-O2` in parallel. Other files (`.o`, `.a`, `.s`) go to the linker. The C of the program itself is one text for `qedc build`. `qedc run`, `qedc test` and `qedc build --quick` cut it into parts, by module, and compile them in parallel. Objects, also those of the program, are cached in the user's cache directory: `~/Library/Caches/qed` on macOS, `$XDG_CACHE_HOME/qed` or `~/.cache/qed` on Linux, `%LOCALAPPDATA%\qed\cache` on Windows. `QED_CACHE_DIR` selects another place.

An object is reused only if the compiler, its flags and the content of the source and of every included header are unchanged. System headers are compared by size and time, on Windows by content. A file whose result depends on more than that (headers named by macros or tested with `__has_include`, `.incbin` data, `__DATE__` and `__TIME__`) is compiled every time. So is one that reaches two different files with the same text: compilers disagree on whether `#pragma once` skips the second. That also holds for headers of installed packages: C++ libraries such as fmt, simdjson and Abseil use `__has_include`, OpenSSL, SQLite, zstd and libuv do not. Everything is compiled every time while a variable like `CPATH` changes the search path, if a configuration file of clang names other files or folders, and if `clang`, `cc` or `gcc` is a script, because it may take options from anywhere. The scripts of Nix are the exception, as long as `NIX_CFLAGS_COMPILE` leads only into `/nix/store`. An object is kept only if every file it was made from is the same before and after the compile, so a file that changes meanwhile leads to one more compile and never to a wrong object. If the compiler is a small program (less than 1 MB), its content counts.

- **Damage:** every file in the cache ends with its length and a checksum. One that does not match is compiled again. The checksum finds accidents, not a forgery. If the linker fails, objects of earlier builds are compiled again as well.
- **Other users:** whoever can write to the cache decides what your programs do. On macOS and Linux the directory is made for you alone. If the group or others can write to it, `qedc` closes it and starts with an empty one. It does not use a directory that belongs to another user, or an open one that `QED_CACHE_DIR` names and that holds other files too: it says so once (`warning: this build does not use the object cache: ...`) and compiles everything. Access lists (`ls -le` on macOS) are not looked at. On Windows `%LOCALAPPDATA%` is closed to other users by its access rights and `qedc` checks nothing more: if you set `QED_CACHE_DIR`, choose a directory that only you can write to.
- **Size:** once an hour a build removes objects that nobody used for 30 days, and the oldest ones beyond 4000 files or 2 GiB. A file dated more than an hour into the future counts as the oldest. What the build itself uses always stays.
- **Deleting it:** the directory can be deleted at any time, also during a build, which links its own copies.

A build that is killed leaves a directory `.qed_<process>_<number>` in the directory for temporary files. A later build removes it, at most once an hour, and never one of a `qedc` that still runs. A program whose `qedc run` was killed goes on without its directory.

---

## 15. Error Codes Reference

| Range | Category | Key Codes |
| :--- | :--- | :--- |
| `E01xx` | Lexer | Invalid token, unterminated string/comment, bad numeric literal |
| `E02xx` | Parser, Imports & Packages | `E0200`–`E0229` syntax errors (`E0229`: format string); `E0231` a branch of a value gives none; `E0232` a tuple with one member or more than eight; `E0233` wrong declaration of an interface; `E0234` a name that belongs to the compiler; `E0235` an inline array in the wrong place or with a wrong length; `E0250` module not found; `E0252` duplicate import alias/symbol; `E0253` missing selectively imported symbol; `E0260`–`E0263` `qed.toml` / dependency / scaffold errors |
| `E03xx` | Type Checker & Sema | `E0300` duplicate declaration; `E0301` type mismatch; `E0303` invalid `main` signature; `E0304` missing `main`; `E0305` missing return; `E0307` unknown type/module; `E0309` undefined var/const; `E0313` unknown field, or a write to a field that belongs to the standard library; `E0314` invalid cast; `E0319` non-exhaustive enum `match`; `E0320` non-constant `const`; `E0321` `move` of something that has no ownership, or inside a contract; `E0322` generic instantiation error; `E0323` C variadic function declared without `...`; `E0324` `?` on or in something that is not a matching `Result` or `Option`; `E0325` a `Result` that nobody looks at; `E0326` a type does not have an interface, or a method does not fit it; `E0327` an interface used as something it is not, or a contract in it that names more than the parameters; `E0328` an `extern struct` passed by value in an assembly backend |
| `E04xx` | Formal Prover & Memory | `E0400` `prove` failed; `E0401` `ensures` failed; `E0402` `requires` failed; `E0403` `invariant` failed; `E0404` division/modulo by zero; `E0405` slice out-of-bounds or negative alloc length; `E0406` use-after-free / use-after-move / escaping borrow / dangling alias; `E0407` double-free / alias-free / arena-free; `E0408` arena pointer escape; `E0409` null pointer dereference; `E0410` container changed inside a loop over it; `E0411` contract with a side effect; `E0420` value that cannot cross to another thread; `E0421` module variable used in a thread; `E0422` parallel loop that changes what it shares, or a thread that returns a part of its argument; `E0423` `attempt` in a program that gives functions to C |
| `E05xx` | Assembler & Linker | C compiler/linker failure (`clang` / `cc` / `gcc`) |
