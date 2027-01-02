pub const QED_LLM_SPEC: &str = r#"# QED Language Specification v0.2 (LLM Reference)

QED (`.qed`, compiler `qedc`) is a statically typed, C-compatible systems language compiling natively to **ARM64 macOS**, **x86_64 Linux**, and **x86_64 Windows** (`--target arm64-macos | x86_64-linux | x86_64-windows`, aliases `win64` / `windows` / `x64-windows`, auto-detected by default) with built-in **formal verification** (`requires`, `ensures`, `invariant`, `prove`, slice bounds proofs), **direct C FFI** (`extern fn`), a **standard library (`std/`)**, and **release hardening (`--safe`)**.

## 1. CLI Commands & Projects (`qed.toml`)
- `qedc --version` / `qedc -V` — Print the compiler version.
- `qedc new <name> [--lib]` / `qedc init [--lib]` — Scaffold a new QED application or library with `qed.toml` and `src/main.qed` (or `src/lib.qed`).
- `qedc verify [file.qed] [--strict] [--json] [--facts [file:]line]` — Type-check & formally verify contracts/proofs/bounds.
- `qedc build [file.qed] [extra.c ...] [-o out] [-l<lib>] [-framework <Name>] [--quick] [--emit-asm out.s] [--strict] [--safe] [--safe-seed <N>] [--no-opt] [--keep-checks] [--backend c|asm] [-g] [--json]`
- `qedc run [file.qed] [extra.c ...] [-l<lib>] [--strict] [--safe] [--no-opt] [--keep-checks] [--backend c|asm] [-g] [--json] [-- <program args...>]`
- `qedc test [file.qed] [extra.c ...] [-l<lib>] [--strict] [--safe] [--no-opt] [--keep-checks] [--backend c|asm] [-g] [--filter <text>] [--json]` — Run all `test "..."` blocks. A failed or crashed test prints `[FAIL] name (file:line)`, the others still run, exit code 1. Tests write to stdout, also their stderr.
- `qedc asm [file.qed] [--target <t>] [--strict] [--safe] [--no-opt]` — Print generated native assembly.
- `qedc runtime` — Print the C file that assembly from `qedc asm` links with (printing, runtime checks).
- `qedc spec` — Print this specification.

When `[file.qed]` is omitted, `qedc` automatically walks upward to find `qed.toml` (using `[package].entry`, `[build]` defaults `strict`/`safe`/`target`/`c_files`/`libs`/`frameworks`, and `[dependencies]` with `path = "..."` or `git = "..."` + optional `rev`/`branch`/`tag`). `qedc build` outputs `build/<name>` by default.

Build inputs and output paths must be distinct. A failed link preserves the previous executable. The compiler reports excessive syntax nesting (256 levels, `E0230`) and import chains longer than 256 modules (`E0254`).
Manifest arrays and tables may nest up to 64 levels (`E0260`). Generic expansion allows 16 rounds, 4096 generated specializations per program and 16 KiB per generated name (`E0322`).

Tip for LLMs: pass `--json` to get structured diagnostics (`code`, `file`, `line`, `col`, `message`, `hint`, `counterexample`).

## 2. Types
- Primitives: `int` (i64), `u8` / `byte` (0..255), `float` (f64), `bool`, `str` (C `const char*`), `ptr` (C `void*`), `void`.
- Other numbers: `i8`, `i16`, `u16`, `i32`, `u32`, `u64`, `f32` work everywhere (locals, fields, `f32[]`, `Vec<i32>`, `extern fn`) with their true size in arrays. Overflow wraps at the width. No implicit conversion (`x as int`, `y as f32`), indexes, counts and range bounds are `int`: `a[i as int]`. Only `i32` in an `extern fn` signature also takes and gives an `int`. `u64` divides, compares, shifts right and prints without a sign; `x as int` keeps the bits; decimal literals above 9223372036854775807 are `u64`; hex ones are where a `u64` is expected. `u64` math on written numbers must fit (`18446744073709551615 + 1` is `E0301`); variables, constants and `as u64` wrap.
- `f32` rounds after every operation like C `float`. The prover knows integer ranges and wrapping and proves nothing about float values.
- Raw C pointers: `*int`, `*float`, `*u8` (1-byte stride!), `*str`, `*MyStruct`.
- Functions without a name: `sort_by(a, fn(x: int, y: int) -> int { return y - x; })` or `fn(x: int) -> int => x + 1`. Array of functions: `(fn(int) -> int)[]`.
- Closures: such a function may use the variables around it; its type is then `closure(T1) -> R`. Unchanged plain values are copied, owners are borrowed (must not outlive them, `E0406`), changed variables are shared. `move fn(...)` takes ownership and keeps private copies: `return move fn() -> int { n += 1; return n; };`. A borrow that a passed closure stores counts for the caller: `xs.each(fn(i: int) { b.p = b.a; }); b.a = null;` makes reading `b.p` `E0406`. One owner, can be a field, `Vec`/`Option`/`Map` value or result; no compare, key or clone. A `fn` fits where a `closure` is expected, never the other way (C callbacks need `fn`, `E0301`).
- Function values: `fn(T1, T2) -> R` first-class pointers to QED functions (`let p = even; p(7)`, parameters/returns/struct fields, `pick(true)(9)`); parameters and results may be structs and enums by value; functions with `own` parameters or `requires`/`ensures` are rejected as plain function values (`E0301`/`E0402`), arity is `E0318`, and `null` is rejected (`E0301`).
- Safe length-tracked slices: `int[]`, `float[]`, `u8[]` with `.len`, `.ptr`, and SMT-proven bounds!
- `a[1..3]`, `a[..n]`, `a[n..]`, `a[0..=n]` copy a part of a slice, `Vec` (gives `T[]`) or `str`; the ends are proven or checked (`E0405`). A range cannot be assigned to. `s[i]` on a `str` is one byte (`u8`), read only.
- User types: `struct Name { field: Type; }` (`new Name { ... }` yields heap pointer `*Name`; `Name { ... }` yields an inline copy-by-value struct for copyable fields, including nested value fields and generics; a by-value struct with owned fields is owned by its variable, field or element, and `let r = rows[0]`, `for r in rows` and `r: Row` are borrowed copies that cannot replace or give away owned parts (`E0406`): change `rows[0].name = ...`, take `own r: Row` or use `move`; an `extern fn` takes only `extern struct` by value), and `enum Name { A, B = 5, C }`.
- Number literals and constants take the type of their context (`byte == '\n'`, `bytes[0] = 65`, `x * 2` with a float `x`); values never convert on their own.
- Explicit casts: `x as float`, `f as int`, `n as u8`, `b as int`, `s as *u8`, `buf as str`, `p as ptr`.

## 3. Syntax (C-like, semicolons required)
### Imports, Packages & Standard Library
```
import std/fs;                          // fs.read_file(p)->str (owned, "" on err), fs.try_read_file(p)->Result<str,IoError>, fs.write_file(p,s)->bool, fs.append_file(p,s)->bool, fs.exists(p)->bool, fopen/fclose/fread/fwrite; pipes and /dev/stdin work
// fs.try_write_file(p,s), fs.try_append_file(p,s) -> Result<int,WriteError> (bytes); IoError = NotFound | ReadError; WriteError = NotFound | Denied | NoSpace | Failed
// fs.is_file(p), is_dir(p), mkdir(p), rename(from,to) (replaces a file), remove_file(p), remove_dir(p) (empty only), copy_file(src,dst) (no overwrite) -> bool
// fs.list_dir(p) -> Result<*Vec<str>,IoError> (names without . and .., filesystem order)
import path;                            // join(base,child), basename(p), dirname(p), ext(p) (includes dot), is_absolute(p)
import time;                            // unix(), unix_ms(), monotonic_ms(), sleep_ms(ms)->bool (0..86400000 inclusive), iso_utc(seconds)->str
import random;                          // range(start,end)->int [start,end), unit()->float [0,1), choice<T>(items:T[])->T requires nonempty
import fs;                              // bare single-segment std fallback (local/project files win)
import bytes;                           // binary u8[] buffers (also import std.bytes;)
// bytes.from_str(s)->u8[], to_str(data)->Result<str,BytesError> (rejects NUL and invalid UTF-8)
// bytes.to_hex(data)->str (lowercase), from_hex(s)->Result<u8[],BytesError> (hex pairs only)
// bytes.slice(data,start,end)->u8[] (copy, 0 <= start <= end <= data.len), concat(a,b)->u8[], equals(a,b)->bool
// bytes.compare(a,b)->int (like memcmp), compare_range(a,b,at,count)->int (count bytes of b from at)
// bytes.copy_range(to,to_at,from,from_at,count) (in place, ranges may overlap)
// bytes.read_file(path)->Result<u8[],BytesError>, write_file(path,data)->bool (binary, overwrite)
// BytesError = Nul | InvalidUtf8 | InvalidHex | OpenFailed | ReadFailed
import net; import url; import json;    // short std modules -> std/net.qed, std/url.qed, std/json.qed
import std.str as s;                    // all returned text is owned; offsets are bytes, case and spaces are ASCII
// s.len, is_empty, equals, compare(a,b)->-1/0/1, bytes(s)->u8[] (copy; use it to index large texts), starts_with, ends_with, contains, count(s,sub), find(s,sub)->int (-1 if absent), find_from(s,sub,at), rfind
// s.slice(s,start,end) (clamps), concat, repeat(s,n), replace(s,old,new), trim, trim_start, trim_end, upper, lower
// s.split(s,sep)->*Vec<str> (keeps empty pieces), lines(s) (drops \n and \r\n), words(s), join(*Vec<str>,sep), join_slice(str[],sep)
// s.to_int, s.to_float (lenient), s.parse_int(s)->Result<int,ParseError>, s.parse_float(s)->Result<float,ParseError>
import std.strbuf { StrBuf, new_strbuf }; // linear text building: strbuf_with_capacity(n), b.append(str), append_byte(u8), append_int, append_u64, append_float (shortest), append_bytes(u8[]), append_slice(s,start,end) (clamps), slice(start,end), find(sub,from) (both go straight to the offset; str.slice and str.find_from read the text before it, so cut large texts from a StrBuf), len, clear(), truncate(n), to_str() copy, b.finish()->str (takes b, no copy)
// Slices and Vec have methods without an import: sort (numbers, str), sort_by(fn(a:T,b:T)->int), sort_by_key(fn(x:T)->number), each(f), map(f)->*Vec<U>, filter(f)->*Vec<T>, fold(start,f), find_index(f) (-1), any(f), all(f), count(f), contains, index_of, min, max, binary_search, lower_bound, join(sep); slices also reverse, is_sorted
import std.sort as sort;                // sort<T>(T[]) for int/float/u8 (radix; NaN last), sort_by<T>(items, closure(T,T)->int) stable, sort_by_key<T,K>(items, closure(T)->K), reverse<T>, is_sorted<T>, min<T>/max<T> [require len>0]
// sort.lower_bound<T>(sorted,x)->int, binary_search<T>(sorted,x)->int (-1 if absent); for a Vec: sort_vec<T>, sort_vec_by<T>, sort_strings(*Vec<str>), lower_bound_vec<T>, binary_search_vec<T>, min_vec<T>, max_vec<T>
import std.fmt as fmt;                  // number(float)->str (shortest text that reads back), fixed(x,decimals), hex(n), binary(n), thousands(n), zero_pad(n,width), pad_left(s,width,fill_byte), pad_right (width in characters)
// No import needed: Option, Result, Vec, new_vec, Map, new_map, Set, new_set, StrBuf, new_strbuf. Some(x), None, Ok(x), Err(e) are short for Option.Some(x) ...
import std/option { Option };           // enum Option<T> { None, Some(T) }: is_some(), is_none(), get_or(fallback) (reads), unwrap_or(own fallback), unwrap(), expect(msg) (take the payload; the last two panic on None)
import std/result { Result };           // enum Result<T,E> { Ok(T), Err(E) }: is_ok(), is_err(), get_or(fallback), unwrap_or(own fallback), unwrap(), expect(msg) (panic with the error)
import std/map { Map, new_map };        // hash map in insertion order, keys int/u8/bool/str/enum and structs of these (by content; a type with its own `equals` also needs `fn hash(self) -> int`): new_map<K,V>(), map_with_capacity<K,V>(n), len, insert(own k, own v)->bool (true if new), get(k)->Option<V>, get_or(k, fallback), at(k) (borrowed, k must exist), contains(k), remove(k)->bool, take(k)->Option<V> (removes the entry, gives its value away), is_empty(), clear()
// for (let i = m.first(); i >= 0; i = m.next(i)) { m.key_at(i); m.value_at(i); m.set_at(i, own v); }  m.find(k)->int position or -1, m.entry(k, own v)->int position, added if missing, m.remove_at(i)
// map.add<K>(m, k, delta) counts into Map<K,int>; map.keys<K,V>(m), map.values<K,V>(m) -> *Vec of copies. get and get_or copy numbers, plain structs and str; *T, T[] and enums holding them or str are borrowed until the map changes, and map.values copies structs and enums with all they own, but is E0406 for *T and T[]
import std/set { Set, new_set };        // hash set in insertion order: new_set<T>(), set_with_capacity<T>(n), len, insert(own k)->bool, contains(k), remove(k)->bool, is_empty(), clear(), first()/next(i)/item_at(i)/remove_at(i) as in Map, set.items<T>(s)->*Vec<T>
import std/math { clamp_i, PI };        // selective direct imports (functions, consts, structs, enums, generics)
// std/math: libm sqrt cbrt hypot pow exp log log2 log10 sin cos tan asin acos atan atan2 sinh cosh tanh floor ceil trunc round fmod fabs; min_f max_f clamp_f sign_f lerp is_nan is_inf is_finite radians degrees;
// ints: abs_i min_i max_i clamp_i sign_i floor_div floor_mod sqrt_i gcd lcm pow_i(base, exp) (stops on overflow); PI TAU E SQRT2 MAX_INT MIN_INT MAX_FLOAT
import std/vec { Vec, new_vec };        // generic Vec<T>: new_vec<T>(), with_capacity<T>(n), from_slice<T>(T[]) (copies strings), extend_slice<T>(v,T[])
// m[key] on a Map is m.at(key) (the key must exist), m[key] = v inserts or replaces, m[key] += 1, m[key].field = x (in place)
// v[i], v[i] = x, v[i].field = x (in place, also for value structs) are bounds-checked get/set; like slices, v[i] and text[i] get a runtime check if the index is not proven, while v.get(i) has a `requires`
// v.push(own x), v.get(i)/set(i, own x)/remove(i)/swap_remove(i)/swap(i,j) [require 0<=i<len], v.insert(i, own x) [requires 0<=i<=len], v.pop()/first()/last() [require len>0]
// v.extend(own *Vec<T>), v.reverse(), v.reserve(extra), v.truncate(n), v.is_empty(), v.clear(); vec.index_of<T>(v,x)->int (-1 if absent), vec.contains<T>(v,x)->bool
// Fields of Vec, Map, Set, StrBuf are read-only for programs (E0313), no struct literals of them. Only `v.len = n` with 0 <= n <= v.len shortens a Vec whose elements own no memory (or a StrBuf); else truncate(n), clear(), pop()
import url;                             // encode(s)->str (%HH UTF-8 component), decode(s)->Result<str,DecodeError>, param(base,name,value)->str
import net;                             // synchronous HTTP(S) via libcurl: Response{status,body,error,headers}, ok(), header(name), get(url), post_json(url,body), request(method,url,headers,body,timeout_ms); auto -lcurl; TLS verify on, QED_NET_CA_FILE optional CA
// net.get_bytes(url), post_bytes(url,data,content_type), request_bytes(method,url,headers,data,timeout_ms)
// and upload_file(url,field,path) (multipart) return *ByteResponse with body:u8[] (4 MiB), ok(), header(name)
// net.download(url,path)->*Response streams to disk, replaces on 2xx only, empty body. File transfers time out after 60 s.
import json;                            // json.parse(text)->*Document (own copy, strict RFC 8259, depth 64, exact numbers), doc.ok()/error, has/is_null/length/text/integer/number/boolean with
// JSON Pointer paths: doc.text("/users/0/name", fallback). Fast walk by nodes (int, -1 = missing, accepted by every getter): doc.root, doc.find(path), member(node,name), item(node,i), first(node), next(node), count(node),
// key(node), key_is(node,name), text_at/integer_at/number_at/boolean_at(node, fallback), text_is(node,s), is_object/is_array/is_text/is_number/is_boolean/is_null_at(node). for (let m = doc.first(n); m >= 0; m = doc.next(m)) {}
// json.quote(str)->str. let w = json.new_writer(): w.begin_object/end_object/begin_array/end_array(), key(s), text(s), integer(n), unsigned(u64), number(x), boolean(b), null_value(), raw(json), to_str(); commas are placed for you
import std/io;                          // next_line()->Option<str> (None at end of input, any length), read_all()->str, read_all_bytes()->u8[], read_line(max)->str, write(s), write_byte(b), flush()->bool, eprint(s)/eprintln(s) to stderr
// io.open(p)->Result<*Reader,IoError>: r.next_line(), r.close(). Fast output: io.stdout()->*Writer, io.create(p)/io.append(p)->Result<*Writer,WriteError>:
// w.write(s), write_line, write_byte, write_int, write_float, write_bytes, flush()->bool, close()->bool (call one at the end). Take w out with `let r = io.create(p); match move r { ... }`
import std.tcp { listen, connect, Listener, Conn, NetError }; // TCP: listen(host,port), connect(host,port,timeout_ms)->Result<_,NetError>; Listener: accept(), accept_for(ms), port(), close(); Conn: set_deadline(ms) (all later I/O together), clear_deadline(), read(buf)->Ok(0) at the end, read_at(buf,start), write(str), write_bytes(u8[]), write_buf(StrBuf), wait_readable(ms), finish(), peer(), close(). Both close themselves. Never waiting: try_read(buf,start)->Ok(None) if nothing yet, try_write_buf(StrBuf,start)->bytes taken, 0 = no room
// many connections, few threads: let w: *Waiter<T> = new_waiter(); w.park_read(conn, value) / park_write(conn, value) take both; w.next()->Option<*Parked<T>> (next_for(ms)): p.conn, p.value, p.event = Event.Ready|TimedOut (deadline)|Stopped. Park again: w.park_read(move p.conn, move p.value). clone() per thread, len(), close(). T must own all it leads to (E0420)
import std.tls { tls_client, tls_client_with, tls_server, TlsClient, TlsServer }; // TLS over std.tcp, needs OpenSSL 3 or later: tls_client()? / tls_client_with("ca.pem")? .connect(host,port,timeout_ms)->Result<*Conn,str> (always checks certificate and host; tls_client_with(null) is an Err); tls_server("chain.pem","key.pem")? .secure(conn)->Result<bool,str> after accept, does not wait. The Conn then works as usual, also in a Waiter; a cut connection is Err(Closed), not Ok(0)
import std/os;                          // os.args()->*Vec<str> (without program name), os.env(name)->Option<str>, getenv_or(name, fallback), set_env/unset_env, cwd()/set_cwd(p), exit(code), unix_time(); catch_stop() makes Ctrl+C/SIGTERM only set stop_requested()
// os.run(["git","status"])->Result<*Output,RunError>: o.status, o.out, o.err, o.ok(). No shell. os.run_vec(*Vec<str>, stdin_text). RunError = NotFound | Denied | Failed
import std/thread { spawn, start, spawn_with, start_with, attempt, new_mutex, new_channel, new_atomic, parallel_for, parallel_map, cpu_count }; // a thread owns what it is given
// spawn(move fn() -> R { ... })->*Thread<R>, t.join()->R; start(move fn() { ... })->*Task (no result); clone() handles before the closure takes them. spawn_with(f, value) / start_with(f, value) call a function with a value. No join: the thread goes on alone and ends with main. A failed check in any thread ends the program with code 1. Threads that can never go on (circle of lock/join, or every thread waits) end it with 'deadlock' and the places; if some of the waiting work is inside attempt, only the one of these that began to wait last fails
// attempt(move fn() -> R { ... })->Result<R,str>: same thread; a failed check or panic inside prints to stderr and gives Err(text), nothing is unwound (what the work owned leaks). R is not void. Captures and result as for a thread (E0420, E0421, E0422); E0423: not together with extern functions that take callbacks. A Mutex held by failed work is poisoned: lock() fails, m.is_poisoned()->bool (takes the lock for a moment), m.reset(own v)
// new_mutex(v)->*Mutex<T>: let g = m.lock(); g.value += 1; g.unlock() (or end of scope); m.lock().value += 1 holds the lock for this statement. new_atomic(n)->*AtomicInt: load, store, add->new, swap->old, compare_swap(old,n)->bool
// new_channel(cap)->*Channel<T>: send(v)->bool (false if closed), recv()->Option<T> (None if closed and empty), try_recv, close, len. m.clone() makes another handle to give away
// parallel_for(n, shared, closure(S,int)), parallel_map(n, shared, closure(S,int)->R)->*Vec<R>: shared and captures are read-only. E0420: only values that own all their parts (or handles) cross, a closure only if all its captures do; E0421: no module variables in threads; E0422: shared changed or returned (strings the result owns are copied; a thread may `return move v.part`)
import mydep;                           // package from qed.toml [dependencies] (resolves src/lib.qed)
import mydep/submod { helper };         // submodule from dependency package
import utils/log;                       // resolves relative to current file OR <project_root>/src/
```

### Constants, Enums, Match & Bitwise
```
const MASK: int = 0xFF;
const BITS = 0b1010_0101;
const NL = '\n';
const PRIMES = [2, 3, 5];               // static int[]: no allocation, read-only (E0320), `PRIMES[..]` is an owned copy; also str, enum, nested
let hits = 0;                           // variable of the module: `hits += 1`, from outside `stats.hits`
let names: *Vec<str> = new_vec();       // owns its value: assignment frees the old one, `move names` takes it. Needs a type unless number/bool/plain enum/text
// First values: before main, imported modules first, then top to bottom (once per `qedc test` run); never freed at exit.
// A borrow (`let s = names[0]`) ends with a call that may assign `names` (E0406): use `.clone()`. A function using such a variable cannot be a function value (E0406)

enum Mode { Fast, Safe }
enum MyOpt<T> { Empty, Has(T) }

match mode {
    Mode.Fast => { println("fast"); }
    Mode.Safe => { println("safe"); }
} // compiler enforces exhaustiveness on enums (or `_ => { ... }`)
match c { 'a'..='z' | '_' => { println("word"); } 1 | 2 | 5..9 => { } _ => { } } // alternatives, ranges on int/u8; bitwise or: `(1 | 2)`
// `n as Mode` must be a variant: proven, or checked by the matches on Mode (E0314 / E0319 under --strict)

let o: Option<int> = Some(0);
match o {
    Some(x) => { println(x); } // x is scoped to this arm only
    None => { println(-1); }
}

let size = if n > 10 { "big" } else { "small" };               // blocks end with a value without `;`, else is required
let v = match o { Some(x) => x, None => return 1 }; // arms: `pat => value,` or a block; a branch may leave
let text = read(path)?; // Err/None returns from this function, which must return a Result with the same error type (or an Option)
```
- `if`/`match` values and `?` are not allowed in contracts or in the condition/step of `for (;;)`. A local declared in a branch is given away, an outer one is borrowed (`move x` takes it). `r?` moves the payload out of `r`.
- Parameterized enums with payloads (`enum E<T> { A(T), B }`) monomorphize to tag + inline payload; constructors infer from the payload (`let o = Option.Some(1)`) or the expected type (`Option.None`, `Result.Ok(1)` need a typed variable, parameter or return); `Result<void, E>` has a plain `Result.Ok`, patterns bind one payload value, casts between integers and data enums are rejected (`E0314`), and exhaustive match/local-borrow/non-exhaustive checks apply (`E0319`).
- Bitwise operators (on matching whole numbers): `&`, `|`, `^`, `~`, `<<`, `>>`, plus `&=`, `|=`, `^=`, `<<=`, `>>=`.
- Assignment order: target indices left to right, then the value, then the path to the object; bounds are checked last. Each part runs once, also in `get(x).n += 1`. `+=` also appends to a `str`. `x.n += f()` reads `x.n` before it calls `f`; in `get(x).n += f()` both `get` and the read come after `f`.

### Safe Slices (`T[]`), Ownership (RAII), `defer` & `arena`
```
let nums = [10, 20, 30];       // int[], nums.len == 3 — auto-freed on scope exit / early return!
let buf = make float[16];      // zeroed float[], buf.ptr is *float for C FFI — auto-freed!
let grid = make int[h][w];     // h rows of w zeros; the outer slice owns its rows, `move grid[0]` takes one out, `grid[0][..]` copies it
let raw = new u8[64];          // raw *u8 (1-byte elements, calloc) — auto-freed!
let moved = move nums;         // transfers ownership (using `nums` after move is E0406!)
let node = move list.head;     // takes the value of an `own` field and leaves null there (an enum field: its empty variant)
```
- **Zero-GC Lexical Ownership (RAII):** heap values (`T[]`, `new T[n]`, `new Struct`) are automatically freed on every scope exit, early `return`, `break`, and `continue` (no manual `free()` needed; manual `free()` is still supported and statically checked!).
- **Borrow by default, `own` to consume:** function params borrow by default; mark `fn take(own x: int[])` to transfer ownership.
- **Struct field ownership (`own` vs raw `*T`):** `T[]` slice fields and `own field: *T` / `own field: str` fields are **owning** — QED recursively auto-drops them on struct destruction AND drops the old value whenever overwritten (`s.field = new_val`). Plain `field: *T` or `field: str` (without `own`) is non-owning. Functions storing a param into an owning struct field or pointer array (`Vec.push`) automatically consume/transfer ownership.
- **Slices own `str`, rows, owning structs and enums with a `str`, slice or owning struct in a payload:** a store frees the old element, `move a[i]` takes one out, `a[i].clone()` copies it. Slices of `*T` and of enums that only hold `*T` just refer to them, so nobody frees `[new T { .. }]`.
- **String semantics:** `str == str` compares string contents; `str == null` / `str != null` compare the pointer. A null string (`make str[n]`, C results) reads as an empty text: `len` 0, equal to `""`, prints nothing. `f"..."`, `a + b`, `str.concat`, `str.slice`, `str.trim` produce heap-owned strings (auto-freed via RAII). A literal or borrowed string is copied where an owner needs it (`own str` field or parameter, enum payload, `str[]` element); a function that returns a built string on some path always returns an owned one.
- **Borrows are tracked without annotations** through calls, fields, enums, loops and element reads: a value read from an owner (`b.data`, `v.get(i)`, `larger(x, y)`) cannot be used after that owner frees, replaces or moves it (`E0406`). An enum with a borrowed payload is a borrow and is not dropped. Temporaries and ignored results are freed.
- **Borrows in plain fields:** a plain `str`/`*T` field may borrow from its own object or from another one. Set it to `null` or a new value before you read it again once the owner released that memory. A call may get the same object twice, unless the callee releases it through one argument and then uses the other. Use `match move r` to move a payload out of an `own` enum.
- **Linked structures:** use `own next: *Node`; push with `next: move self.head`, pop with `let n = move self.head; self.head = move n.next;`. `self.tail = n; self.head = move n;` is fine if nothing but `if` and simple stores is in between. Dropping a long list does not recurse. Reset plain `tail`/`prev`/`parent` pointers when their node goes away: this is checked when a chain, or its rest behind a node (`n.next = null;`), is freed, but not for a single node that was moved out, a plain pointer in a node that stays, a pointer into the list that a closure or a function with only `e.list` stores, or nodes in a `Vec` of a node. Append with `l.tail.next = n; l.tail = l.tail.next;`, or through a variable after `if last.next == null`.
- **Not freed:** an owned value stored in a plain `*T`/`str` field or in an element of a slice of pointers (`make *T[n]`, `[new T { .. }]`, even in an `own` field). Mark the field `own`, use `Vec<*T>` for the slice. `own v: T` with a plain struct or `ptr` for `T` is a borrow like a plain field.
- **Counted, not checked:** giving a pointer from a plain field to an owner (`free(w.e)`, an `own` parameter or field, a tuple, an enum that goes to an owner). Other copies of the pointer then lead to freed memory and nothing reports it. The report counts the places (`N unchecked frees of plain pointers`, JSON `unchecked_frees`), and `qedc verify` lists them as `[UNCHECKED]` with file and line. Use `own` fields, or set every copy to `null` next.
- **`defer <stmt>` / `defer { ... }`:** deterministic LIFO cleanup for OS/C resources (`defer fclose(f);`).
- **`arena [name] { ... }`:** lexically scoped O(1) bump-pointer region allocator (auto-grows in 64KB chunks, freed in bulk on exit; returning or escaping an arena pointer is `E0408`).
- **Static Memory Safety Proofs:** Use-After-Free / Use-After-Move (`E0406`), Double-Free / Free-of-Arena (`E0407`), Arena Escape (`E0408`). Under `--safe`, dropped slices/structs/arenas are zeroed before `free`.

### Loops, Strings, Methods & Generics
- **Range, slice, Vec, Map and string loops (auto-proven bounds!):** `for i in 0..arr.len { ... }`, `for i in 1..=n` (inclusive), `for i in 0..n step 2`, `for i in n - 1..=0 step -1` (down), `for i, x in arr` (index and element), `for k, v in map` / `for k in map`, `for x in arr { ... }`, `for x in vec { ... }` (canonical `std.vec.Vec<T>`), and `for b in "UTF-8" { ... }` (bytes `u8` up to the first NUL) automatically synthesize `invariant` facts. Sources are evaluated once, lengths once, and mutating/moving/freeing a live `Vec` source (including aliases or mutating calls) is rejected (`E0410`).
- **Loops and patterns:** `loop { ... }` runs until `break`/`return`; `outer: for ...` with `break outer;` / `continue outer;`; `if let Some(v) = x { ... } else { ... }` (also as a value) and `while let Some(v) = next() { ... }`; `let Some(v) = x else { return; };` (the `else` block must leave). A constant in a pattern compares, it is no name: `Some(LIMIT) => ...`, `(LIMIT, _) => ...`.
- **Tuples:** type `(int, str)`, value `(1, "a")`, members `t.0`, two to eight of them (`E0232`); `(x)` is just `x`. `fn f() -> (int, str)`, `let (n, (s, _)) = f();`, `(a, b) = (b, a);`, `for (k, v) in pairs`, nested patterns in `match`: `(0, _) => ...`, `Some((s, 1)) => ...`, `match (a, b) { ... }`. Equality, printing, `clone()`, generic arguments and `Map` keys work, `<` does not. A tuple owns its members like `own` fields: `(node, 1)` moves `node`; `let (a, b) = t;` borrows from `t`, `let (a, b) = move t;` takes them. Contracts: `ensures result.0 >= result.1`.
- **Interfaces:** `interface Shape { fn area(self) -> float ensures result >= 0.0; }` (methods end with `;`, no bodies), `impl Shape for Circle { ... }` in the module of the type, for structs and enums. Bound: `fn f<T: Shape + Named>(x: T)`, static calls. Value: `Shape` without `*` in variables, `own` fields, `Vec<Shape>`, `Shape[]`, `Map`, `Option`; `let s: Shape = new Circle { .. };` and `v.push(circle)` take the object, `show(circle)` with a plain `s: Shape` parameter borrows it. A value is an enum of all types that have the interface: never null (only unfilled memory such as `make Shape[n]` holds empty ones, see `E0409`), no `match` on the type, and generic types (`impl<T> Shape for Box<T>`) and interfaces with `Self` in a signature work only as bounds. An implementation is proven against the contracts of the interface, may not add a `requires`, and callers know only the interface contract, which cannot name `self` or constants. Errors: `E0233` declaration, `E0326` missing or different method, `E0327` wrong use.
- **Equality:** `==` compares `str`, structs, enums and slices by content (`found == None`, `None == found`, `list == [1, 2]`), pointers by address; a method `fn equals(self, other: T) -> bool` replaces it.
- **Copies:** `x.clone()` copies a value with everything it owns (str, slices, `own` pointers, lists, trees, Vec, Map, enum payloads); plain pointers and plain `str` fields stay shared; a method `fn clone(self) -> T` replaces it; `own p: *int` to a raw buffer cannot be cloned (`E0317`).
- **Text blocks:** `"""` ... `"""` and `f"""` ... `"""` hold several lines; the line breaks next to the quotes and the common indentation are dropped, a single `"` needs no backslash.
- **Printing:** `print`/`println`/`f"{x}"` show every value: `Green`, `P { x: 1, name: "a" }`, `Some(1)`, `[1, 2]` for slices and `Vec`, `{"a": 1}` for `Map`. A method `fn to_str(self) -> str` replaces the text of its type. The number of an enum is `c as int`, the address of an object `p as ptr`.
- **Strings out-of-the-box:** `s.len`, `"a" + "b"` concatenation, and `f"x={x}, name={name}"` format strings (auto-freed via RAII or allocated in active `arena`). Layouts: `{x:.2}` digits after the point, `{n:5}` width, `{n:05}` zeros, `{s:<10}`/`{s:>10}` alignment `{n:x}`/`{n:X}`/`{n:b}` hexadecimal and binary digits, `{s:?}` quoted, `{names:,}` elements joined with commas (`[<|>][0][width][.precision][x|X|b|?|,]`, bad ones are `E0229`/`E0301`).
- **Methods (`impl`)** on structs and enums (an enum passes `self` by value)**:** `impl Vec2 { fn len_sq(self) -> float { return self.x * self.x + self.y * self.y; } }` called as `v.len_sq()` (supports `own self`, contracts, methods without `self` called as `Vec2.origin()`, and chaining `v.add(u).len_sq()`).
- **Compile-time Generics (monomorphized):** `struct Box<T> { val: T; }`, `impl<T> Box<T> { ... }`, `fn id<T>(x: T) -> T { return x; }`, instantiated via `new Box { val: 1 }`, `id(42)`, `vec.new_vec<float>()`. Type arguments may be left out where the arguments or the expected type tell them (`let v: *Vec<int> = new_vec();`), else `E0322`; types are always written in full (`*Vec<int>`).

### Function Values & Indirect Calls
```
fn even(x: int) -> bool { return x % 2 == 0; }
fn apply(p: fn(int) -> bool, x: int) -> bool { return p(x); }
fn pick(b: bool) -> fn(int) -> int { if b { return up; } return down; }
```
Function names resolve with local shadowing, imports (`mod.fn` or selective), struct methods/fields, and monomorphization. Direct calls stay direct; calls through values compile to real indirect calls (`blr`, `call`); unknown callback calls are treated as effectful/impure by the verifier and invalidate object field facts.

### Entry Points, Structs, C FFI & Tests
- `fn main()` / `fn main() -> int` / `fn main(argc: int, argv: *str) -> int`
- `struct Vec2 { x: float; y: float; }` → `let v = new Vec2 { x: 1.0, y: 2.0 }; v.x = 3.0; free(v);`
- Names of the compiler are `E0234`: `__qed_*`, `__impl_*`, `__Tuple2`, `__m0`, `__m0_*` (any number). Other names may begin with `__`.
- A call statement that ignores a `Result` is `E0325`: use `?`, `match`, or `let _ = f();`.
- An enum with a `str`, slice or pointer payload is stored in an `own` field: `struct User { own name: Option<str>; }`, `enum Expr { Num(int), Add(*Pair) } struct Pair { own a: Expr; own b: Expr; }`.
- Default arguments: `fn serve(host: str = "localhost", port: int = 8080)`; only for the last parameters, constants only (`E0320`), not in `extern fn`.
- `extern fn sqrt(x: float) -> float;` / `extern "c_sym" fn name(a: ptr) -> i32;`
- C layout: `extern struct Vertex { x: f32; y: f32; color: u32; }` has the field sizes, alignment and padding of C (`bool` is 1 byte). Fields: numbers, `bool`, `str`, `ptr`, `*T`, other extern structs; no `own`, slices, enums (use `i32`). Pass `*Vertex`, `vertices.ptr`, or by value to and from `extern fn` and callbacks (C backend only, `--safe` and `--backend asm` give `E0328`). `size_of<Vertex>()` is C `sizeof`, for any type the size of one `T[]` element.
- Inline arrays: `extern struct H { name: u8[16]; ps: Point[2]; }`, only as such a field (`E0235` elsewhere; `u8[]` is a slice), length a literal 1 to 4096, elements numbers or extern structs of numbers. `H { name: [0; 16], ... }`, `h.name[i]` (checked), `h.ps[i].x = 1`, `h.name.len`, `h.name.ptr`, `for x in h.name` (over a copy), `==`; `h.name[..]` copies into a slice. `[value; count]` also makes slices.
- C variadics need `...`: `extern fn snprintf(buf: ptr, n: int, fmt: str, ...) -> i32;` (integers pass as 64 bits, use `%lld`; no slices or structs; a known C variadic without `...` is `E0323`).
- C callbacks: `extern fn qsort(base: ptr, n: int, size: int, cmp: fn(ptr, ptr) -> i32);`, call `qsort(a.ptr as ptr, a.len, 8, compare)`. The QED function uses `i32` or `int` for `i32`. Callbacks with `i32`/`u8`/`bool`/enum/other narrow parameters must be passed by function name or as a closure; `null` is allowed. C must not get such a function in memory (`struct S { f: fn(u8) -> int; }`, `[f].ptr`, `v.data as ptr`): `E0301`, use `int` or `ptr` parameters there. C may write all that its arguments lead to, also behind `...`, as `ptr` and through function values; check such values again. A plain enum in an `extern fn` or callback signature is a C `int` (32 bits); in memory (`*Mode`, `Mode[]`) it has 8 bytes, use `*i32` for C enums there.
- `print`, `println` and `f""` write a `float` as the shortest text that reads back to the same value (`0.1`, `1`, `0.30000000000000004`), plain from `1e-4` to `1e16` and with an exponent otherwise (`1e+16`, `2.5e-07`). Slices print as `[1, 2, 3]`.
- Builtins: `print(...)`, `println(...)`, `eprint(...)`, `eprintln(...)` (stderr), `assert(cond, "msg");`, `panic("msg");` (ends the program with code 1 and `PANIC (file:line): msg` on stderr; no value or `return` is needed after it; a failed check or `assert` also writes its message to stderr, after all printed text, and gives code 1), `free(p);`, `test "name" { ... }`.

## 4. Formal Verification (Built-in SMT-lite Prover)
- `requires <bool>` / `ensures <bool>` (using `result` and `result.len` for slices; checked at every exit after `defer`, also in `void` functions; parameters mean the passed values) / `invariant <bool>` (checked on entry, fallthrough, AND `continue;`) / `prove(<bool>);`. `assert(cond, ...)` injects `cond` as a path fact.
- Contracts and `prove` have no side effects (`E0411`), at any depth of calls: no writes to memory they did not create, no `free`, `move` or `own` arguments of it, no printing, files, locks or C calls (your own `extern`: only `libm` on numbers), no function value that C or a pointer cast may have written. A method that changes a struct stored by value counts as a write; on a local copy it is fine. Temporaries (strings, a local `Vec`) are fine. `assert` always runs and may have effects. For a call with an effect: `let ok = f(); prove(ok);`.
- What a contract computes has its own obligations (divisor, index, length, `null`, `requires` of a call): write `x != 0 && 64 / x > 1`.
- Models linear integer arithmetic with machine `int` semantics: `+`, `-`, `*`, unary `-` wrap modulo 2^64 (two's complement i64), and linear arithmetic is used only when the result range is proven on the current path. `int` contracts must account for i64 bounds (`MIN`/`MAX`); constant-divisor `/ k`, `% k`, `>> k` (for non-negative dividends), `<< k`, branch-correlated `if/else` joins, `arr.len >= 0` (with the allocation-element-size upper bound), and fresh symbolic vars for struct-field reads are supported.
- Loops: bounds and differences of the `int` locals a loop changes (`i <= j`, `kept <= i`, `k == i + j`) are found without `invariant`, if they hold at first, on every way to the next iteration and at every `break`. Struct fields, slice elements and other relations need an `invariant`. Products of two bounded unknowns (`cells[y * w + x]` with `cells.len == w * h` and upper bounds for `w`, `h`), `a / b`, `a % b` with an unknown `b > 0`, and `x & mask` have exact bounds.
- Integer `/` and `%` automatically verify `divisor != 0` (`E0404`). Division truncates toward zero, `MIN / -1 == MIN`, and `MIN % -1 == 0` on every target.
- Indexing a safe slice `arr[i]` automatically verifies `0 <= i && i < arr.len` (`E0405`); `make T[n]` / `new T[n]` automatically verify `n >= 0` (`E0405`); dereferencing a statically known `null` pointer fails with `E0409`. So does a use of an empty value under `--strict`: `make fn(int) -> int[n]`, `make Shape[n]`, `move`, C code and pointer casts leave functions and interface values that nobody has stored, and a call, `==` or `clone()` of one stops the program. Use `[f, g]`, a `Vec` or `Option<Shape>`; programs without such memory need no proof and have no checks. For an object that C only keeps as a `ptr` for a callback the check stays and counts like an `assert` (`OK (asserts remain)`). Raw `p[i]` is proven like a slice when `new T[n]` is visible in the same function (definite violation: `E0405`); every other raw access is not checked and is counted in the report (`N unchecked raw accesses`, JSON `unchecked_raw_accesses`).
- Inline value structs copy on assignment/argument/array insertion/return (self-assignment safe, nested fields and struct arrays use full recursive sizes, and internal calls pass a hidden result address and independent frame copies; no heap allocation).
- `s.len` of a string is a stable value `>= 0` until bytes may be written through a `*u8`. `place = value` checks the bounds of the slice that `place` names after `value` has run. A slice or string whose field may be replaced by its own index or by a later argument (`p.buf[p.grow()]`) has no known length: call first, index after.
- An `int` field that no statement of the program can make negative (`v.len`, a counter that starts at 0) counts as `>= 0` everywhere. A write that may store a negative number, C code or a cast pointer that reaches the struct turns this off.
- Struct field facts are tracked per object identity across aliases, value copies and `defer`: constructors establish field values (`new_vec` gives `len == 0`), verified body summaries propagate `Vec` `push` (`old_len+1`), `pop` (`old_len-1`), `clear` (`0`), and `set`/`get` (unchanged), while unknown calls, loop exits, and conflicting branch joins invalidate facts. Call arguments with runtime preconditions are evaluated once and checked against saved values.
- `Vec<T>` owns exactly its live `0..len` elements: `get` borrows (mutating/clearing/moving while the borrow is live is `E0406`), `pop` transfers ownership, `set` releases the displaced element, `clear`/drop destroy only live elements, and borrowed string literals inserted into owning positions are copied (`own data: *T` in your own generic struct is one object, freed with its contents, unless the program makes or indexes arrays of `T`: then it only owns the buffer, and the container frees the elements).
- Hybrid mode (default): a check that fails for some input is an error with a counterexample. The compiler has run the function on these values, so the failure is real. What it can neither prove nor refute gets a fast runtime check. `--keep-checks` also keeps the checks of proven facts, to test the prover itself. `--strict` requires a static proof for every obligation. `assert` stays a runtime check in both modes and `--strict` accepts it. The report tries each one: `[PROVEN]` if it always holds, else `[RUNTIME]`, counted as `N runtime-checked (N by assert)`, like a `panic` that may be reached and every call of `unwrap()` or `expect()` in the program (never proven; use `match` or `else` instead). The verdict is `Q.E.D.` only if no assert of the program itself is left, else `OK (asserts remain)`; the check the compiler adds to a range with a `step` counts too, the asserts in `test` blocks do not. Asserts inside the standard library (missing key of `m[key]`, capacity) are `[LIBRARY]`, do not change the verdict, and are counted on a line below it: `N checks inside the standard library stay at run time`, JSON `library_checks`. Use `prove` for what must hold statically.
- `strict fn f(...)` (also in `impl`): everything in this function has to be proven, in every mode. An unproven check says `not known here: <fact>`; `qedc verify file.qed --facts <line>` prints all that is known in front of a line. Later proofs rely on an `assert`. There is no unchecked `assume`.

## 5. Optimizer & Release Hardening (`--safe`)
- `build`, `run` and `test` emit C by default and compile it with the system compiler at `-O3` (`clang`, `cc` or MinGW `gcc`). `--no-opt` skips the QED passes and uses `-O0`. `-g` adds debug data with QED lines and variable names.
- `--backend asm` selects qedc's own assembly generator. `--safe`, another `--target` and `qedc asm` always use it. It has its own optimizer: constant folding & reassociation, strength reduction, dead code & dead store elimination, constant/copy propagation, small-function inlining, loop-weighted register allocation, loop rotation and a target peephole pass.
- Both backends turn tail recursion & associative accumulator recursion into loops, and give the same results: wrapping integers, shift counts modulo 64, saturating `float as int` (NaN is 0), left-to-right evaluation, no fused multiply-add.
- Native files (`.c`, `.m`, `.mm`, `.cc`, `.cpp`, `.cxx`) are compiled with `-O2` in parallel. `run`, `test` and `build --quick` also split the C of the program by module, so an edit compiles only what it changed; plain `build` compiles one text, which may run up to about 7% faster: measure speed with it. Objects are cached by compiler, flags, source and included headers in the user's cache directory (`QED_CACHE_DIR` overrides it), with a checksum. The cache is closed to other users, and off if the C compiler is a script. Functions of two modules that call each other may run out of stack at another depth in `run` than in plain `build`.
- `--safe` (with optional `--safe-seed <N>`) hardens the binary: Control Flow Flattening + opaque predicates + MBA constant encoding + compile-time rolling-XOR string encryption (not for strings inside constant arrays) + internal symbol hiding & linker strip + stack frame zeroing on return.
"#;
