# Changelog

## 0.3 (Unreleased)

This draft covers the commits after `d0bb39a`. Commits between the tag `v0.2.0` and `d0bb39a` are not listed yet.

### New features

**Tuples** hold two to eight values. [Guide](GUIDE.md#tuples)

```qed
fn divide(a: int, b: int) -> (int, int) requires b > 0 { return (a / b, a % b); }

fn main() {
    let (q, r) = divide(17, 5);
    println(q, r, (1, "a"));        // 3 2 (1, "a")
}
```

**Interfaces** can be bounds of type parameters and types of values. [Guide](GUIDE.md#interfaces)

```qed
interface Shape { fn area(self) -> int ensures result >= 0; }
struct Square { side: int; }
impl Shape for Square {
    fn area(self) -> int { if self.side < 0 || self.side > 1000 { return 0; } return self.side * self.side; }
}

fn twice<T: Shape>(s: T) -> int { return s.area() * 2; }
fn show(s: Shape) { println(s.area()); }

fn main() {
    let s = new Square { side: 3 };
    println(twice(s));              // 18
    show(s);                        // 9
}
```

**Closures** use the variables around them. Lists have `each`, `map`, `filter`, `fold`, `find_index`, `any`, `all`, `count` and `sort_by_key`. [Guide](GUIDE.md#closures)

```qed
fn main() {
    let limit = 2;
    let total = 0;
    [1, 2, 3, 4].filter(fn(x: int) -> bool => x > limit).each(fn(x: int) { total += x; });
    println(total);                 // 7
}
```

**`panic(message)`** ends the program with its file and line, and no value is needed after it. `Option` and `Result` have `unwrap()` and `expect(message)`, which name the line of the call and the error. A function of your own with the name `panic` keeps working. [Guide](GUIDE.md#built-in-functions)

**Threads**: `std/thread` has threads, mutexes, atomic numbers, channels and parallel loops. The compiler rejects data races between QED threads (`E0420`, `E0421`, `E0422`). [Guide](GUIDE.md#threads)

```qed
import std.thread { spawn, new_mutex };

fn main() {
    let sum = new_mutex(0);
    let mine = sum.clone();
    let worker = spawn(move fn() -> int { mine.lock().value += 5; return 1; });
    println(worker.join(), sum.lock().value);    // 1 5
}
```

**TCP**: `std/tcp` has listeners and connections with deadlines, for clients and servers. Both close themselves. `os.catch_stop()` lets a program finish its work after Ctrl+C or `SIGTERM`. [Guide](GUIDE.md#tcp-connections)

```qed
import std.tcp { connect, listen, NetError };

fn greet() -> Result<void, NetError> {
    let server = listen("127.0.0.1", 0)?;
    let client = connect("127.0.0.1", server.port(), 1000)?;
    client.write("hi")?;                // both are closed here
    return Ok;
}

fn main() { println(greet().is_ok()); }
```

**Narrow numbers**: `i8`, `i16`, `u16`, `i32`, `u32` and `f32` have their true size in memory. Integers wrap at their width.

```qed
fn main() {
    let x: i8 = 127;
    x += 1;
    println(x, size_of<i8>());      // -128 1
}
```

**`extern struct`** has the layout of the C compiler, and `size_of<T>()` gives the size of an element. [Guide](GUIDE.md#structs-with-the-layout-of-c)

```qed
extern struct Color { r: u8; g: u8; b: u8; a: u8; }

fn main() { println(size_of<Color>()); }         // 4
```

**Variables of a module** can own memory: strings, slices, `Vec`, `Map`, structs and enums.

```qed
let names: *Vec<str> = new_vec<str>();

fn main() { names.push("a"); println(names); }   // ["a"]
```

**Prover**

- `--keep-checks` leaves the runtime checks of proven facts in the program, to test the prover.
- Many loops need no `invariant` any more: QED finds bounds of variables and differences between them (`kept <= i`, `k == i + j`) itself. Products and quotients of two unknowns have bounds, so `cells[y * w + x]` proves from the bounds of its parts.
- `strict fn` requires proofs for everything in one function, in every mode.
- An unproven check says which fact is missing, reports list unproven `assert`s, and `qedc verify file.qed --facts <line>` shows what is known in front of a line.
- The work of the prover for one function has a fixed limit. Checks beyond it run in the program.
- An `int` field that no statement can make negative, such as `Vec.len`, is known to be at least 0.
- An enum value is known to be one of its variants, so `table[color as int]` proves.

**Examples**: [chess](examples/chess/README.md), [gzip](examples/gzip/README.md), a [path tracer](examples/raytracer/README.md), an [SQL database](examples/database/README.md), [Rill](examples/rill/README.md), a scripting language, and an [HTTP server](examples/server/README.md).

### Fixed

- Memory: enums that hold memory leaked when they lay in an ordinary slice.
- Memory: some uses of freed memory were accepted. They are listed under breaking changes.
- Memory: deep trees whose nodes lead through several types overflowed the stack when they were freed.
- Memory: valid programs were rejected with `E0406` when they passed on the error of a `Result<*T, E>`, took one entry out of a container and went on using the others, or moved an owned variable into a call whose later argument contains `?`, `if` or `match`.
- Prover: after a proven `prove(...)` whose condition called a function that never returns, or divided by a value that may be 0, a later false `prove` could count as proven.
- Prover: a counterexample could describe a state that never comes up, and a correct program was refused. The compiler now runs the function on the values before it reports them. If it cannot confirm the failure, the check runs in the program, or `--strict` reports it as not proven.
- Prover: a typed pointer from C may lead inside a known object. Proofs that ignored this were wrong.
- The compiler crashed on `a[c.position()].x = 1` if the program had a method named `position` or `check_index`.
- Prover: a `match` without `_` counted as proven for enums that C passes to a callback, that `move` had emptied, or that were read from unfilled memory of a `Vec`.
- `--safe` cleared only a part of a freed slice whose elements are not 8 bytes wide.
- Type inference now finds the same enum type that the program writes out.
- Function values work in shared libraries and in `test` blocks.

### Breaking changes

These programs compiled before and do not compile now.

1. A slice owns the enums in it that have a string, a slice or an owning struct in a payload, also `Option<str>`. `[s]` and `a[0] = s` move an owned variable `s`. A borrowed value, such as a parameter or another element, needs `clone()`; if its payloads hold only strings, it is still copied without it. Nothing changes for enums that hold only numbers or plain pointers.

   ```qed
   enum Shape { Dot, Line(int[]) }

   fn main() {
       let s = Shape.Line([1, 2]);
       let a = [s.clone(), Shape.Dot];   // `[s, Shape.Dot]` would move s
       a[1] = a[0].clone();              // before: a[1] = a[0];
       println(s, a);
   }
   ```

   A variable that borrows an element of such a slice can no longer be used after the element is replaced: `let s = a[0]; a[0] = Shape.Dot; println(s);` is `E0406`.

2. Under `--strict`, a contract may no longer be proven (`E0401`) when it relies on a field after a write through another typed pointer, in a program where C functions take or return typed pointers. Check the value again with `if`, or read it before the write.

3. More uses of freed memory are found (`E0406`): an element read through `v.data` after `v.clear()` in the same function, and an entry that was moved to another container and outlives what it points to. These programs read freed memory.

`sort_by` and `sort_vec_by` take a `closure(T, T) -> int` now. Plain functions still fit.

How this was checked: 1,987 programs that the test suite compiles, and 1,033 more from the old tests, examples, libraries and documents, were given to both compilers. Other programs may be affected in ways that these do not show.

### Known limits

- **Interfaces:** a generic type can have an interface only as a bound, not as a value. The `impl` stands in the module of the type. There is no conversion back to the concrete type. A caller knows only the contract of the interface.
- **Tuples:** `<` and `sort()` are not defined for them. C functions cannot take them.
- **Closures:** they cannot be compared or cloned, and C callbacks take only functions without captures. The prover does not know what a closure returns.
- **Threads:** two threads that wait for each other are not detected. A failed check in any thread ends the whole program. The prover knows only the type of a value that comes from `lock()`, `load()` or `recv()`.
- **TCP:** no TLS and no waiting for many connections at once: a server needs a thread for each open connection. The timeout of `connect` does not cover the name lookup.
- **`extern struct`:** no inline arrays, unions, bit fields or packed structs. Passing one by value needs the C backend; `--safe` and `--backend asm` report `E0328`.
- **`--strict`:** `assert` stays a runtime check. The summary does not count it, an unproven one is listed as `[ASSERT]`. A range with a `step` contains such a check for ends close to the largest or smallest `int`. Raw pointer accesses that are not proven are only counted.
- **`f32`:** the prover treats its values as unknown.
