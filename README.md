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
import math { clamp_i }; // bare single-segment std import (local files win)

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

Imports support `/` or `.`, aliases, selective symbol imports, `src/`-root paths, and `[dependencies]`. Standard-library modules can be imported with the explicit `std.`/`std/` form or with a short single-segment name; local/project modules take precedence and explicit `std.*` always selects the standard module:

```qed
import math; import math { clamp_i }; import math as m;
import vec { Vec, new_vec };
import net; import url; import json;
import std.math as explicit_std; // explicit standard module
import utils;
```

## Binary data

Use `import bytes;` for binary files, hex and UTF-8 conversions. A buffer is a regular `u8[]`, so a zero byte counts toward its length.

```qed
import bytes;

fn main() {
    let data = [0 as u8, 255 as u8, 65 as u8];
    let hex = bytes.to_hex(data);
    println(data.len, hex);  // 3 00ff41
}
```

Run [the bytes example](examples/bytes/main.qed) with `qedc run examples/bytes/main.qed --strict`. See the [binary data guide](GUIDE.md#binary-data) for file I/O and error handling.

## HTTP, URL and JSON

Synchronous textual HTTP(S) is in `std/net` (backed by the system libcurl through a small built-in C adapter); `url` and `json` work without libcurl:

```qed
import net;
import url;
import json;

fn main(argc: int, argv: *str) -> int {
    if argc < 2 { return 2; }
    let endpoint = url.param(argv[1], "q", "чай с мятой");
    let r = net.get(endpoint);
    if !r.ok() {
        println(r.status, r.error);
        return 1;
    }
    let doc = json.parse(r.body);
    if !doc.ok() {
        println(doc.error);
        return 1;
    }
    let name = doc.text("/users/0/name", "no results");
    println(name);
    return 0;
}
```

POST with a safely quoted untrusted string:

```qed
import net;
import json;

fn post_name(endpoint: str, untrusted: str) -> int {
    let quoted = json.quote(untrusted);
    let payload = "{\"name\":" + quoted + "}";
    let r = net.post_json(endpoint, payload);
    if !r.ok() {
        println(r.status, r.error);
        return 1;
    }
    println(r.body);
    return 0;
}
```

- `url.encode`, `url.decode`, `url.param`; `json.parse`, `Document` JSON Pointer getters (`has`, `is_null`, `length`, `text`, `integer`, `number`, `boolean`), `json.quote`.
- Programs resolving the canonical `std/net` automatically link the built-in adapter and `-lcurl`; no manual C file or linker flag is required. `qedc verify`/`asm` and programs without `std/net` do not need libcurl. TLS verification is always on; `QED_NET_CA_FILE` may select an explicit CA file. Missing libcurl headers/library gives `E0502` with a platform hint.
- See [`examples/web_client/main.qed`](examples/web_client/main.qed) and [`examples/web_client/post.qed`](examples/web_client/post.qed).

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
- **Standard Library** — `std/math`, `std/str`, `std/bytes`, `std/fs`, `std/os`, `std/io`, `std/vec` (`Vec<T>`), `std/url`, `std/json`, `std/net` (HTTP/HTTPS via libcurl), plus short single-segment imports.
- **LLM Tooling** — `qedc spec` and structured `--json` diagnostics (`code`, `file`, `line`, `col`, `hint`, `counterexample`).

## Documentation

See [`GUIDE.md`](GUIDE.md) for the complete language reference (types, memory/ownership rules, formal verification, `qed.toml`, C FFI, standard library, `--safe`, and error codes).

## License

[Apache-2.0](LICENSE)
