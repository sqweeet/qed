# Changelog

## 0.4 (Unreleased)

All changes since 0.3.

### Breaking changes

**The messages of failed checks go to standard error**, no longer to standard output: contract violations, `ASSERTION FAILED`, division by zero, index and allocation errors, and the deadlock report. The texts and the exit code 1 stay the same. [Guide](GUIDE.md#built-in-functions)

- A script that reads these messages from the output of a program has to read stderr, for example with `app 2>&1`.
- What the program printed before the failure is written out first, also inside `attempt` and in threads. A terminal or a file that takes both streams has them in order. As before, a `Writer` of `std/io` loses what it did not `flush()`. This order now holds for the message of `panic` too, which could come before text that was printed earlier.
- `qedc test` still shows everything on standard output, in order. What a test itself writes to stderr now comes there as well.
- Each message is one write, so the messages of two threads do not mix, on Windows too. The same holds for `eprintln`, also the one of `std/io`.
- Assembly from `qedc asm` that checks something at run time needs the C file from `qedc runtime`.

**An empty range in a `match` is an error also if an end is negative or calculated** (`E0319`), such as `-5..-7` or `5..2 - 1`. Such an arm never ran. Swap the ends or remove the arm; `5..2` was an error before.

**Arithmetic on written `u64` numbers has to fit** (`E0301`): `18446744073709551615 + 1` and `0 - 9223372036854775808` are errors. This concerns only programs for an earlier state of 0.4, where the first gave 0, as 0.3 has no `u64`. Variables, constants and numbers with `as u64` still wrap.

**Some names inside of the standard library are gone or changed.** They were not meant for programs: `strlen` of `std.map` (`E0253`, use `s.len`), `find_hashed` of `Map`, `c_stderr` of `std.io` (use `eprint`), and `receive` of `std.thread`, which has one more parameter (use `channel.recv()`).

### New features

**Many TCP connections with few threads.** `Waiter<T>` of `std/tcp` keeps connections that wait, each with a value, and gives them back when they can go on, their deadline is over, or the waiter is closed. It uses `epoll`, `kqueue` or `WSAPoll`. `Conn` has `try_read` and `try_write_buf`, which never wait. [Guide](GUIDE.md#many-connections)

`examples/server` uses it: idle and slow clients hold no worker, `--workers` is now twice the number of processors, and `--connections` limits the open connections. A handler that fails ends only its request, with the answer 500. The memory of the request is given back; what the handler itself had made stays allocated. If no worker can build its routes any more, `serve` gives `false` and the server ends with code 1.

**TLS** for servers and clients: `std/tls` encrypts connections of `std/tcp` with OpenSSL 3 or later. Clients always check certificates and host names. Only programs that import the module need OpenSSL. `examples/server/tls.qed` is the example server with TLS. [Guide](GUIDE.md#tls)

**Deadlocks end the program with a message** that names the places, instead of waiting forever: threads that wait for each other's Mutex or `join`, and programs in which every thread waits. If work inside of `attempt` takes part, only that work fails. There is no false alarm for threads that sleep, compute, read or run C code. [Guide](GUIDE.md#deadlocks)

**`attempt` of `std/thread` contains a failure**, for example to one request of a server. A failed check or `panic` in the work gives an `Err`, and the program goes on. A Mutex that the work held is poisoned: `lock()` fails until `reset(value)`, and `is_poisoned()` asks. It takes the lock for a moment, so it waits while another thread holds it. Without `attempt` a failure ends the whole program as before. [Guide](GUIDE.md#work-that-may-fail)

```qed
match attempt(move fn() -> int { return answer(request); }) {
    Ok(n) => { println(n); }
    Err(why) => { println("failed:", why); }
}
```

**`u64`** is a whole number from 0 to 18446744073709551615. It wraps, divides, compares, shifts right, prints, sorts and converts to and from `float` as `uint64_t` does in C, on every backend. [Guide](GUIDE.md#narrow-numbers)

```qed
fn hash(text: str) -> u64 {
    let h: u64 = 14695981039346656037;
    for i in 0..text.len { h = (h ^ text[i] as u64) * 1099511628211; }
    return h;
}

fn main() {
    let h = hash("qed");
    println(h, h % 1024, f"{h:x}");     // 8128250867774843373 493 70cd591952fae9ed
}
```

- It works in fields, arrays, enums, `match` ranges, `Map` keys, constants, `extern fn`, callbacks and `extern struct`.
- `"18446744073709551615".parse_u64()` and `std.str.parse_u64` read it.
- The prover knows its range. It leaves what it cannot decide above the largest `int` to a check at run time, and its counterexamples reach the upper half.
- A struct, enum, function or variable of the program that is called `u64` keeps its meaning.

**Inline arrays** in an `extern struct`: `data: u8[16];` is C's `uint8_t data[16]`. [Guide](GUIDE.md#inline-arrays)

```qed
extern struct Packet { kind: u8; data: u8[16]; }

fn main() {
    let p = Packet { kind: 1, data: [0; 16] };
    p.data[3] = 7;
    println(p.data.len, p.data[3], size_of<Packet>());     // 16 7 17
}
```

- Indexes are checked. Elements are numbers or `extern struct`s of numbers, and `rows: Row[4]` with an array in `Row` works.
- `[value; count]` repeats a value, in a slice too: `let zeros = [0; 8];`.

### Changes

- The C functions inside of `std/thread` can be called only by that module (`E0420`).
- Fewer valid programs are refused with `E0406`. [Guide](GUIDE.md#linked-structures)
  - Variables that walk a list or a tree stay usable while nodes below them are cut out: removing behind a cursor, `prev` and `cur` in a loop, inserting in order, and growing a trie. In nodes with a plain field for nodes of their own structure, such as `prev`, `before.next = move at.next;` in such a loop is still refused.
  - `l.tail = n; l.head = move n;` is accepted: a plain field may point to a node that gets its owner a few statements later.
  - A call of a captured closure that never changes counts as a call of this closure, not of every closure of its type.
  - After `let n = move l.head; if n == null { return; }`, pointers such as `l.tail` stay usable on the path that returns.
  - `a = a;` and `a[i] = a[i];` keep the value. Therefore `sort_by`, `sort_by_key` and `reverse` work on slices of an interface, such as `Shape[]`.
- The message of a Mutex that is locked twice by one thread names the place: `this thread already holds the lock of the Mutex (main.qed:9)`.
- A decimal literal from 9223372036854775808 to 18446744073709551615 is a `u64`. It was the error `E0107`.
- `-9223372036854775808` is the smallest `int`. It was the error `E0301`.
- `Writer.unsigned(n)` of `std/json` and `StrBuf.append_u64(n)` write a `u64`.
- Maps with text keys are faster. A lookup compares keys of up to 15 bytes without reading the copy the map owns. The map takes 16 more bytes per entry for that. Our benchmark `map_str` took 264 ms instead of 328 on an Intel Xeon, and 207 instead of 272 on an AMD EPYC. All times here are from [these tables](benchmarks/vs_go/README.md).
- Trees, lists and other programs with many small objects are faster. A dropped struct of 16 to 64 bytes that other objects can hold gives its memory to the next `new` of that size, up to 1 MB for each size. Our benchmark `trees` took 970 ms instead of 1249 on the Xeon, and 601 instead of 996 on the EPYC. The memory it keeps can hold back more than that: a page returns to the system only when every object in it is free. A program that made 6 million objects of 32 bytes and dropped them in scattered order kept 184 MB, and 120 MB before this change. Programs with threads, sockets or C functions of their own, and builds with `-g`, `--no-opt`, `--safe` or `--backend asm` use only `malloc` and `free`.
- `println` is about 6% slower than in 0.3: 95 ms instead of 89 for a million lines with two numbers. The cause is not known.
- A null text, such as an element of `make str[2]`, is the empty text as a key of a Map or Set. It ended the program with a read of address 0.
- Programs that use `std/math` or other functions of libm need no `-lm` on Linux any more.
- A directory of the program that is named `std` is no longer trusted with its arrays and casts like the standard library. Only the directory that the compiler uses is.

### Faster builds

- `qedc run`, `qedc test` and the new `qedc build --quick` cut the C of a program into parts by module, compile them in parallel and keep the objects in the cache. After an edit only the changed parts are compiled again. Such a program behaves the same and may be up to about 7% slower than one from plain `qedc build`, which still compiles one text: measure with that. After an edit, examples/server builds in 784 ms with `--quick` and in 2656 ms without, and `json` of the benchmarks in 211 and 590 ms. The first build with an empty cache can take longer with `--quick`: 862 ms instead of 247 for `map_str`.
- `qedc build` caches the object of the program, so a build without a change only links: 93 ms instead of 593 for `json`. A build after an edit is as slow as before without `--quick`. [Guide](GUIDE.md#native-files-and-the-object-cache)
- The object cache notices more: a header that is replaced during the compile, a nearer header behind `%:include`, a comment or a spliced line, and what a header of an installed package looks for. It is off if the C compiler is a script, except for those of Nix. Every file has a checksum, so a damaged one is compiled again.
- On macOS and Linux the cache is closed to other users: one that the group or others can write to is closed and emptied. The cache is limited to 2 GiB, may be deleted during a build, and survives files dated in the future, which made every build fail. [Guide](GUIDE.md#native-files-and-the-object-cache)
- C code whose functions are named like those in the C of the program links with `run` as with `build`.
- Temporary files of a killed build are removed by a later one.
- Checking and proving takes about a fifth less time.

### Fixes

- A large literal of an `extern struct` with inline arrays no longer makes the C compiler run for minutes, also when a few of its numbers are only known at run time.
- Apple ARM64: `--safe` builds functions with more than a megabyte of code. The linker reported `fixup value out of range`.
- Windows, `--backend asm` and `--safe`: a function with more than a page of locals, such as an inline array of 512 `int`s, could end the program with an access violation.
- `let x: u64 = -(-9223372036854775808);` works. The error named a number that is not the result.
- A message about two types of the same name from different modules names the modules: `expects 'one.Pair', found 'two.Pair'`.
- An import of several names that do not exist always reports the first one.

### Known limits

- **`Waiter`:** on Windows each round of waiting looks at every connection, so it slows down with their number.
- **`std/tls`:** no client certificates, no ALPN, no TLS 1.3 session tickets, one certificate for each server. On macOS OpenSSL has to come from Homebrew.
- **`Waiter` and `std/tls`:** the lookup of a host name in `connect` waits without a deadline, as in 0.3.
- **Deadlocks:** a thread that waits in C code, for a connection or for input counts as running, so a wait for such a thread is not reported.
- **Inline arrays** stand only in fields of an `extern struct`, have 1 to 4096 elements, and cannot hold `str`, `ptr` or `*T`.
- **`u64`:** the prover does not reason about products and divisors that are not constants when a value may be above 9223372036854775807; such checks stay in the program.
- The hash of Map and Set has no secret, as in 0.3. Somebody who chooses the keys can make a Map slow: 20,000 text keys made to collide took about 300 ms to insert on an Apple M5 Pro, and 20,000 other keys about 1 ms. The time grows with the square of the number of keys, and such keys are quick to make. Limit how many keys from outside go into one Map.
- A program that uses `attempt` cannot give functions to its own C code (`E0423`), not inside an object either.
- The limits of 0.3 below still hold, except these: deadlocks are found now, `attempt` keeps a failed check from ending the whole program, `std/tcp` has TLS and can wait for many connections, an `extern struct` can hold inline arrays, `sort_by` works on `Shape[]`, and a closure that never changes does not count as every closure of its type.

## 0.3 (Unreleased)

All changes since version 0.2.0. Read [breaking changes](#breaking-changes-1) first if you have programs for 0.2.0: some of them keep compiling and print something else.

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

**Errors and missing values**: `?` passes an error on, `else` gives a default, and `if` and `match` are values. `Option`, `Result`, `Vec`, `Map` and `Set` need no import. [Guide](GUIDE.md#-for-result-and-option)

```qed
import std.str { parse_int, ParseError };

fn sum(a: str, b: str) -> Result<int, ParseError> { return Ok(parse_int(a)? + parse_int(b)?); }

fn main() {
    let Ok(n) = sum("4", "5") else { return; };
    let size = if n > 5 { "big" } else { "small" };
    println(n, size);               // 9 big
    if let Err(e) = sum("4", "x") { println(e); }    // Invalid
}
```

**Loops and patterns**: `for key, value`, `for i, x`, `0..=n`, `step`, `loop`, `while let`, and labels for `break` and `continue`. A pattern can have alternatives and ranges. [Guide](GUIDE.md#loops)

```qed
fn main() {
    let ages = new_map<str, int>();
    ages["Ann"] = 31;
    ages["Bob"] = 12;
    for name, age in ages {
        let group = match age { 0..=12 | 65..=120 => "half price", _ => "full price" };
        println(name, group);       // Ann full price, then Bob half price
    }
    outer: for i in 0..=9 step 3 {
        for j in 0..3 { if i * j == 6 { break outer; } }
        println(i);                 // 0
    }                               // 3 is not printed: 3 * 2 is 6
}
```

**Less to write**

- Number literals take the type of their place, and type arguments are inferred.
- Parameters can have default values. Enums can have methods, and `impl` can have functions without `self`.
- `v[i]`, `m[key]`, `s[i]`, `a[1..3]`, `text += "x"`, `%=`, and text blocks with `"""`.
- Strings, slices and `Vec` have methods such as `split`, `trim`, `sort`, `reverse`, `contains` and `join`.
- Functions without a name: `sort_by(a, fn(x: int, y: int) -> int => y - x)`.
- `x & 1 == 0` means `(x & 1) == 0`. In 0.2.0 it was a type error, so no program changes its meaning.
- The compiler reports one error per function, not only the first one.

**Printing and comparing**: `println` and f-strings print structs, enums, slices, `Vec` and `Map`. `==` compares structs, enums and slices, `clone()` copies any value that can have a second owner, and f-strings have layouts. [Guide](GUIDE.md#printing-values)

```qed
struct Point { x: int; y: int; }

fn main() {
    let a = [Point { x: 1, y: 2 }];
    let b = a.clone();
    println(a, a == b);                       // [Point { x: 1, y: 2 }] true
    let word = "hi";
    println(f"{3.14159:.2} {255:x} {[1, 2]:,} {word:>5}|");   // 3.14 ff 1, 2    hi|
}
```

**Memory**: slices can own their rows (`make int[h][w]`), structs that own memory can be stored by value, owned fields can hold enums, `move a.b` takes a value out of a field, and values of a `Map` can be changed in place. `clone()` of your own container needs a method `clone` that you write, because the compiler does not know the length of its array (`E0317`). An array literal that a call only reads, as in `["in", "like"].contains(word)`, allocates nothing. A field `own v: T` with a plain struct or `ptr` only borrows what these point to. [Guide](GUIDE.md#8-memory-management-zero-gc-raii-move-defer-arena)

**Standard library**

- New modules: `std/fmt`, `std/sort`, `std/strbuf`, `std/list` and `std/thread`.
- `Map` and `Set` are faster and keep the order of insertion.
- `std/str` has `split`, `lines`, `replace`, `join`, `parse_int` and more, without quadratic paths.
- `std/json` walks a document by nodes and writes JSON. `std/bytes` compares and copies ranges. `std/io` and `std/fs` read and write in bulk and report errors. `std/os` runs programs and reads arguments and the environment.

**C and native code**

- `build`, `run` and `test` compile through C at `-O3`. `--backend asm` selects the generator of qedc, `-g` adds debug data, and compiled C files are cached. [Guide](GUIDE.md#code-generation)
- The object cache compiles a damaged object again, does not keep an object whose source or header changed during the compile, notices a change in a header that `#pragma once` skipped, and is closed to other users. It is off if the C compiler is a script. [Guide](GUIDE.md#native-files-and-the-object-cache)
- Functions that nothing calls are left out of the program, memory that is filled right away is not cleared first, and the C compiler knows which slices cannot overlap because of their element types. Printing a float is faster.
- `extern fn` can take a variable number of arguments (`...`), and C can call QED functions. [Guide](GUIDE.md#11-c-interoperability-ffi)

**Command line**: `qedc test` goes on after a failed or crashed test, and `--filter` picks tests by name. `eprint` and `eprintln` write to standard error. `qedc run` says why a program crashed.

**Prover**

- The report counts every `assert` and `panic` of the program that may stop it, and every call of `unwrap()` or `expect()`. `Q.E.D.` appears only if the program itself has no check left. Asserts inside the standard library, such as the one for a missing key of `m[key]`, are counted on a line below it. Raw pointer accesses that nothing checks are counted next to it. `--strict` still accepts `assert`. [Guide](GUIDE.md#hybrid-vs---strict-mode)
- The number in a cast to an enum has to be a variant.
- Proofs are found faster, and shifts by a constant and more counters are understood.
- `--keep-checks` leaves the runtime checks of proven facts in the program, to test the prover.
- Many loops need no `invariant` any more: QED finds bounds of variables and differences between them (`kept <= i`, `k == i + j`) itself. Products and quotients of two unknowns have bounds, so `cells[y * w + x]` proves from the bounds of its parts.
- `strict fn` requires proofs for everything in one function, in every mode.
- An unproven check says which fact is missing, and `qedc verify file.qed --facts <line>` shows what is known in front of a line.
- The work of the prover for one function has a fixed limit. Checks beyond it run in the program.
- An `int` field that no statement can make negative, such as `Vec.len`, is known to be at least 0.
- An enum value is known to be one of its variants, so `table[color as int]` proves.

**Examples**: [chess](examples/chess/README.md), [gzip](examples/gzip/README.md), a [path tracer](examples/raytracer/README.md), an [SQL database](examples/database/README.md) and [Rill](examples/rill/README.md), a scripting language, a [word indexer](examples/indexer/README.md) with threads, an [HTTP server](examples/server/README.md), and [Lemma](examples/terminal/README.md), a terminal for macOS.

### Fixed

- Memory: the ownership analysis is new. It accepts more valid programs, and it finds uses of freed memory and double frees that 0.2.0 compiled. Some valid programs of 0.2.0 ended with a double free; they work now.
- Memory: enums that hold memory leaked when they lay in an ordinary slice.
- Memory: some uses of freed memory were accepted. They are listed under breaking changes.
- Memory: deep trees whose nodes lead through several types overflowed the stack when they were freed.
- Memory: valid programs were rejected with `E0406` when they passed on the error of a `Result<*T, E>`, took one entry out of a container and went on using the others, or moved an owned variable into a call whose later argument contains `?`, `if` or `match`.
- Memory: a write into a nested struct was lost when its value needed temporaries: after `d.c.tag = s[0..1][0].tag % 2;`, `d.c.tag` had its old value, although `prove(d.c.tag < 2)` was proven.
- Prover: a contract that calls a function with its own `requires` checked the inner one with the arguments of the outer call. `requires get(q, i + 5) == 1` could run `get` with an index that it forbids, and a valid call could stop with a violation. Contracts more than three calls deep were not checked. Now every level is, also if a contract calls its own function. A loop `invariant` with such a call could crash the compiler.
- Prover: after a proven `prove(...)` whose condition called a function that never returns, or divided by a value that may be 0, a later false `prove` could count as proven.
- Prover: a counterexample could describe a state that never comes up, and a correct program was refused. The compiler now runs the function on the values before it reports them. If it cannot confirm the failure, the check runs in the program, or `--strict` reports it as not proven.
- Prover: proofs that ignored a second name for an object, a `defer`, or a copy of a struct were wrong.
- Prover: a method with a runtime-checked `requires` changed a copy of its struct.
- Calls in tail position could use a parameter after it got its new value, or free it twice. A call such as `f(t, n + s.len)`, where `t` becomes the new `s`, gave wrong numbers.
- Comparisons with NaN were wrong on x86.
- Pattern errors name both types: `let Ok(text) = f()` for a function that returns `str` said "undefined variable".
- Prover: a typed pointer from C may lead inside a known object. Proofs that ignored this were wrong.
- `b[f()] += 5` and `a[f()].x += 5` called `f` twice.
- `match` with an enum inside of a tuple or a payload, such as `Ok(C.R)`: a number that is no variant (from C, a pointer cast, or zeroed memory if no variant is 0) went into the last arm if that arm had another variant, such as `Err(e)`, and its payload was read with the wrong type. `--strict` accepted it. The program stops there now, and `--strict` reports `E0319`.
- `make fn(int) -> int[2]` and `make Shape[2]` hold values that nobody has stored. `--strict` accepted a call of such a function, which ended in a memory fault, and an empty value of an interface counted as one of the first type that has it. The same goes for functions in structs and tuples, behind `move`, in unfilled memory of a `Vec` or a `Map`, from C and behind a pointer cast. Such a use stops the program with a message now, and `--strict` reports `E0409`. An object that C only keeps as a `ptr` for a callback is checked too, and `--strict` counts that check like an `assert`. Programs that cannot have an empty value get no checks. [Guide](GUIDE.md#empty-values)
- An enum with payloads and no variant `0`, such as `enum E { N = 1, A(int), B(str) }`: a zeroed value went into the last arm, and its payload was read with the wrong type.
- `match`: a `_` arm after arms for all variants of an enum inside of a pattern was rejected as unreachable, although it takes the numbers that are no variants.
- Prover: a `match` without `_` counted as proven for enums that C passes to a callback, that `move` had emptied, or that were read from unfilled memory of a `Vec`, a `Map` or a `Set` (`m.vals[i]`). The same goes for a value that a function of `std.thread` makes from a `ptr` of the program.
- Prover: `--strict` refused a `match` without `_` on an enum without a variant `0` if the program sorted such values or sent them through a `Mutex` or a `Channel`.
- `--safe` cleared only a part of a freed slice whose elements are not 8 bytes wide.
- `--safe`: two threads that used the same string literal for the first time at once could read garbage.
- macOS: `lock()` could stop the program with "this thread already holds the lock of the Mutex" although it did not, when one thread ended while another took its first lock.
- Type inference now finds the same enum type that the program writes out.
- Function values work in shared libraries and in `test` blocks.
- Apple ARM64: a callback with `extern struct`s by value got wrong numbers in the `i32`, `u8`, `bool` and other narrow parameters behind them once the arguments reached the stack.
- Apple ARM64: a C function called through a variable got wrong numbers in the `i32` parameters behind `extern struct`s by value once the arguments reached the stack.
- An enum that C returned or passed to a callback had garbage in its upper half: `next() == Col.Red` was `false` for a C function that returned `RED`, which is -1. It is a C `int` now, see [breaking changes](#programs-that-behave-differently).
- A method with `self: P` called through a `*P` gets a copy of the struct. The C backend stopped with `E0502`.
- A method of `P` whose `self` has another type, such as `self: *Q`, could read memory behind the object. Calling it is an error now (`E0301`).
- Prover: the fields of `p[0]` are those of `p`, so after `let v = p[0]` it knows `v.x`.
- `--strict` accepted programs that read outside of an array after C code had changed an index or an enum. The prover did not see writes by a C function that was called through a variable, a parameter or a field, that got the object behind `...` or inside of another object as `ptr`, or that called a function of the program from there. `let f = fill; f(p); println([10, 20][p.x]);` counted as proven. The checks for freed memory and for shared memory in threads had the same gap where a C function and a QED function have the same type.
- A callback behind `...` got garbage in its `u8`, `bool`, `i32` and enum parameters if it also takes an `extern struct` by value.
- `i < 0 || i >= v.len` is understood after a call that may have changed `v`.
- A struct, enum, `Option` or tuple parameter that `ensures` uses as a whole (`g(p)`, `p.area()`, `result == p`) means the value that the caller passed, as the guide says. After a change in the body it was the changed one: true claims stopped the program or were refused with a wrong counterexample, and false ones passed. `--strict` counted some false claims as proven: with `p.s = "xyz" + "q"; return p.s.len;`, `ensures result == p.s.len` was Q.E.D. for a caller that passed a string of 2 bytes. If the body has released or moved a part of the parameter, a claim about the whole is an error (`E0406`). A length like `p.s.len` always works.

### Breaking changes

#### Programs that behave differently

These programs still compile. Check them for the following places.

1. `|` in a pattern separates alternatives. `1 | 2` took the value 3 in 0.2.0, and takes 1 and 2 now.
2. `==` on slices compares the elements. It compared the addresses.
3. Printing has changed. Floats have as many digits as they need (`0.1 + 0.2` is `0.30000000000000004`, `1e8` is `100000000`). An enum without payloads prints its name; `E.A as int` gives the number. A `Vec` or a slice prints its elements, not an address.
4. `println(a, f())` calls `f` before it writes anything. Output of `f` came after `a`.
5. A struct that is passed by value is copied before later arguments run, so `two(p, p.bump())` gets the old `p`. The order for `get(c).v += f(c)` is now: first `f(c)`, then `get(c)` and the read of `v`.
6. Casts from `float` to `int` saturate, and NaN gives 0. On x86, NaN and too large numbers gave the smallest `int`.
7. An enum in the signature of an `extern fn` or a callback is an `int` of C with 32 bits. It was passed as 64 bits, which was wrong for C enums. If your C function declares `int64_t` there, write `int` in QED and cast.
8. A constant in the place of a payload is compared. `Some(K)` with `const K = 5;` took every `Some` and gave the payload the name `K`. It takes only `Some(5)` now, like `5` or `(K, _)`. Use a name that is no constant to get the payload:

   ```qed
   import std.option { Option };
   const LIMIT = 5;
   fn main() {
       let o: Option<int> = Option.Some(4);
       match o {
           Option.Some(LIMIT) => { println("the limit"); }   // 0.2.0 came here, and LIMIT was 4
           _ => { println("another number"); }               // now
       }
   }
   ```

   A match with only `Some(LIMIT)` and `None` is an error now (`E0319`), and so is a constant of another type (`E0301`).

#### Programs that do not compile any more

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

2. Programs cannot write the fields of `Vec`, `Map`, `Set` and `StrBuf`, or build them from a literal (`E0313`). Use `new_vec`, `with_capacity`, `reserve`, `truncate`, `clear` and `pop`. `v.len = n` still works, but only to make the `Vec` or `StrBuf` shorter, and not for a `Vec` whose elements own memory. A larger `n` is refused or stopped at run time.

3. More uses of freed memory, double frees and values that outlive their `arena` are found (`E0406`, `E0407`, `E0408`). Examples are an element read through `v.data` after `v.clear()`, `[r, r]` with an owned `r`, and an object that is freed while another variable still points into it. `a[0] = b[0]` with two pointers to structs that own memory is refused too, because both would own the same text. It ended with a double free. Copy the fields instead, as in `a.name = b.name;`. The compiler also follows a string that is borrowed by an object without an owner, as in `new W { e: new E { text: c.s } }` with a plain field `e`: `b.e = w.e; c.s = "new"; println(b.e.text);` read freed memory in every version before this one. Give `E` its own copy, `own text: str`, or read it before the owner changes.

   Lists and trees: a plain pointer to a node (`list.tail`, `tree.last`) can no longer be read after the nodes it may lead to were freed. `list.head.next = null; println(list.tail.val);` read freed memory, and so did the same store in another function, through a plain pointer (`box.list.head = null;`), or after `let r = move list.head;` when `r` was freed. `let r = move cursor.next; list.head = r;` frees all nodes up to the cursor, which counts too. Set the pointer again first. Appending, inserting, removing and reversing are not affected. If you append through a variable, test it: `if last.next == null { last.next = n; }`. [Guide](GUIDE.md#struct-field-ownership-own-vs-raw-t)

4. A `Result` that nothing looks at is an error (`E0325`). Write `let _ = f();` to ignore it.

5. A C function with variable arguments needs `...` in its declaration (`E0323`): `extern fn printf(fmt: str, ...) -> i32;`.

6. A number that is no variant cannot be cast to an enum (`77 as Op`, `E0314`), and a constant has to fit its type (`const B: u8 = 300;`, `E0301`).

7. Assigning to a field of a temporary copy is an error (`E0301`): `p().x = 5;` had no effect.

8. More false claims are found: a counterexample, an index outside of `new T[n]`, or a wrong invariant that 0.2.0 left to a runtime check is an error now. Under `--strict`, some claims are no longer proven (`E0400`, `E0401`, `E0405`) because 0.2.0 ignored a second pointer to the same object. This includes a field after a write through another typed pointer, in a program where C functions take or return typed pointers. Check the value again with `if`, or read it before the write. It also includes everything that a C function can reach through `...`, through a `ptr`, through a struct by value, or when it is called through a variable (`E0319`, `E0402`, `E0405`).

9. Under `--strict`, a cast to an enum needs a proof that the number is a variant (`E0314`, `E0319`). A `match` with an enum inside of a pattern needs a `_` if the enum may hold a number that is no variant. A use of a function or an interface value from `make T[n]`, `new T[n]` or other memory with zeros is refused (`E0409`), also if the program fills the elements first: use a list `[f, g]`, a `Vec` or `Option<Shape>`.

10. `requires`, `ensures`, `invariant` and `prove` cannot have side effects (`E0411`). A function they call, directly or through others, may not write to memory it did not create, free it or give it away, print, or call C code that may do so. Of your own `extern` functions only those of `libm` on numbers are allowed there, whatever the name of the others, and no function value that C may have written. The prover ignored such writes: it proved false claims, dropped checks and let programs print freed memory. Make the call before the contract and name its result there, or use `assert`, which always runs. [Guide](GUIDE.md#contracts-have-no-side-effects)

    ```qed
    fn pay(a: *Account, n: int) -> bool { a.sum -= n; return a.sum >= 0; }

    let ok = pay(a, 5);   // before: prove(pay(a, 5));
    prove(ok);
    ```

11. A contract proves what it computes itself, though not that the functions it calls come to their end: a proven one does not run, so a `panic` in such a function does not stop the program. `ensures 64 / x == 64 / x` was proven also for `x == 0`; now `--strict` refuses it (`E0404`), and without it the check stays in the program. The same holds for indexes and lengths (`E0405`), `null` (`E0409`), casts to an enum (`E0314`) and the `requires` of a call in a contract (`E0402`). Guard them: `x != 0 && 64 / x > 1`.

12. Names that begin with `__qed_` or `__impl_`, and `__Tuple2` or `__m0` with any number, belong to the compiler (`E0234`). Rename them. Other names may begin with `__`.

13. Enums and C, all `E0301`: an enum with a variant outside of 32 bits in the signature of an `extern fn` or a callback, a callback with enum parameters that is anything but a function name or a closure, and, behind `...`, a function with narrow or enum parameters that is anything but a function name or a closure.

14. C code cannot get a function with narrow or enum parameters in memory (`E0301`): in a field of a struct, in an array or in a `Vec`, also as `ptr` or behind `...`. C leaves the upper bits of such arguments undefined, so the function read wrong numbers. Use `int` or `ptr` for its parameters, or pass the function by its name as an argument. Behind `...`, a function cannot take slices, functions, ordinary structs or enums with payloads.

   ```qed
   struct Events { key: fn(int) -> void; }   // before: fn(u8) -> void
   ```

`sort_by` and `sort_vec_by` take a `closure(T, T) -> int` now. Plain functions still fit. Tools that read the output of `qedc` should use `--json`: the text of the reports has changed, and `runtime_checked` now includes `asserts`. The checks inside the standard library are in `library_checks`.

How this was checked: the compilers of 0.2.0 and 0.3 were given 1,987 programs that the test suite compiles and 348 more from the tests, examples, libraries and documents of 0.2.0. We compared which programs they accept and what 500 of them print, and read the differences in output. We also compared 468 combinations of operators, and 850 programs that use words such as `loop`, `step` or `Vec` as their own names. The comparison of the 1,987 programs was made before the last fixes of the borrow rules, which refuse a few more programs. Other programs may be affected in ways that these do not show.

### Known limits

- **Interfaces:** a generic type can have an interface only as a bound, not as a value. The `impl` stands in the module of the type. There is no conversion back to the concrete type. A caller knows only the contract of the interface.
- **Sorting interface values:** `sort_by` on a slice `Shape[]` is `E0406` inside of `sort.qed`. Use a `Vec<Shape>` and `sort.sort_vec_by(v, ...)`.
- **Tuples:** `<` and `sort()` are not defined for them. C functions cannot take them.
- **Closures:** they cannot be compared or cloned, and C callbacks take only functions without captures. The prover does not know what a closure returns. If a closure reads a string, it cannot be called in the statement that replaces this string inside another closure of the same type: with `let r = fn() -> int { return s.len; };`, the statement `s = s + f"{r()}";` there is `E0406`. Call it before: `let n = r(); s = s + f"{n}";`. Outside of a closure the statement compiles. [Guide](GUIDE.md#borrowed-values)
- **Threads:** two threads that wait for each other are not detected. A failed check in any thread ends the whole program. The prover knows only the type of a value that comes from `lock()`, `load()` or `recv()`.
- **TCP:** no TLS and no waiting for many connections at once: a server needs a thread for each open connection. The timeout of `connect` does not cover the name lookup.
- **`extern struct`:** no inline arrays, unions, bit fields or packed structs. Passing one by value needs the C backend; `--safe` and `--backend asm` report `E0328`.
- **Borrow rules:** some valid programs are refused, mostly recursion over a list whose nodes also lead to other objects through plain fields, and a borrow that is stored in an object without an owner after a second pointer to it was made. [Guide](GUIDE.md#borrowed-values)
- **Nodes taken out of a list:** if one node is taken out and freed while the rest stays (`let n = move list.head; list.head = move n.next;`), the compiler does not notice that `list.tail` led to this node. Reset it yourself: `if list.head == null { list.tail = null; }`.
- **Use after free that is not detected, also as Q.E.D. under `--strict`:** set such a pointer again, or to `null`, before you read it. [Guide](GUIDE.md#borrowed-values)
  - A plain pointer in a node that stays, to a node behind it that is freed: `list.head.near = list.head.next; list.head.next = null; println(list.head.near.val);`.
  - A pointer into a list that a closure stores, or a function that gets the list through a field: after `let f = fn() { l.tail = l.head.next; }; f();`, `l.head.next = null; println(l.tail.v);`. The same with `e.list.tail = e.list.head.next;` for a parameter `e`.
  - An object taken from a slice of pointers: `let v = [new_box(), new_box()]; let b = v[0]; b.p = b.a; b.a = null; println(b.p.v);`, also in `for b in v`. A `Vec` is not affected.
  - A node owned by a `Vec` in another node: `tree.last = tree.kids.get(0); tree.kids.clear(); println(tree.last.val);`, also after `pop` and `remove`.
- **Use after free that is only counted:** a pointer from a plain field can be given to an owner, by `free(w.e)`, an `own` parameter, an `own` field, a tuple, or an enum that itself goes to an owner. The compiler does not notice that other copies of this pointer lead to freed memory after that. `b.e = w.e; free(w.e); println(b.e.n);` compiles and reads freed memory, and so does `eat(w.e); println(w.e.n);` with `fn eat(own e: *E)`. Giving the same field to two owners frees it twice. The report counts all such places (`1 unchecked free of a plain pointer`) and `qedc verify` lists them. Declare the field `own`, or set every copy to `null` right after it. [Guide](GUIDE.md#borrowed-values)
- **Memory that stays allocated until the program ends:** what plain fields and variables of a module hold, and the old contents of an object that a generic function replaces through a pointer, as in `fn put<T>(a: *T, x: T) { a[0] = x; }`. `panic` ends the program without running `defer`.
- **Raw memory:** the compiler trusts `ptr` and C code. The report counts the raw accesses that nothing checks.
- **`arena`:** an array inside it does not free heap values that a nested block puts into it. They stay allocated until the program ends. Build such arrays outside of the `arena`, or use a `Vec`. The same happens to the old contents of a copy `a[..]` in which the program stores values of the `arena`, as in `let w = a[..]; w[0] = User { ... };`.
- **`--strict`:** `assert` stays a runtime check; the report counts it. A range with a `step` contains such a check for ends close to the largest or smallest `int`, and so does every closure that uses variables around it, for the case that it was moved away. That check counts for the program only if the program itself calls such a closure, and for the standard library in `xs.map(f)`. Raw pointer accesses that are not proven, and frees of plain pointers, are only counted.
- **`f32`:** the prover treats its values as unknown.
