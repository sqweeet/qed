# QED

[![CI](https://github.com/sqweeet/qed/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/sqweeet/qed/actions/workflows/ci.yml)

A statically typed, C-compatible systems programming language with built-in formal verification, zero-GC memory management, and native code generation for **ARM64 macOS**, **x86_64 Linux**, and **x86_64 Windows** — implemented in pure Rust with zero external dependencies.

## Install

### Apple Silicon macOS and x86_64 Linux

```sh
curl -fsSL https://github.com/sqweeet/qed/releases/latest/download/install.sh | sh
```

Open a new terminal or run `export PATH="$HOME/.qed/bin:$PATH"` in the current one. Check the installation with `qedc --version`.

The [installer](scripts/install.sh) downloads a prebuilt compiler and its matching `std/`, checks the archive against the SHA-256 digest embedded in the release script, then verifies a small QED program before switching `~/.qed/bin/qedc`. It runs without Rust or sudo. Re-run the command to update. To review a specific installer first and leave your shell profile alone, run the following commands one at a time.

```sh
curl -fsSL https://github.com/sqweeet/qed/releases/download/v0.2.0/install.sh -o install.sh
less install.sh
sh install.sh --no-modify-path
```

The default setup adds a PATH line to your Zsh, Bash or sh profile when needed. For Fish, run `fish_add_path "$HOME/.qed/bin"`. To uninstall, remove the QED profile entry, the `~/.qed/bin/qedc` symlink and the corresponding directories in `~/.qed/versions/`.

### Windows x86_64

Extract [qed-x86_64-windows.zip](https://github.com/sqweeet/qed/releases/latest/download/qed-x86_64-windows.zip) and add the extracted directory to PATH. Keep `std` beside `qedc.exe`. [GitHub Releases](https://github.com/sqweeet/qed/releases/latest) also provides the macOS and Linux archives and `SHA256SUMS`.

### Native tools and building from source

To link and run QED programs, install Xcode Command Line Tools on macOS, `cc` on Linux (e.g. `build-essential` on Ubuntu), or MinGW-w64 GCC on Windows (MSYS2 UCRT64). The compiler can verify programs without a linker.

For a source build, install stable Rust and run

```sh
git clone https://github.com/sqweeet/qed.git
cd qed
cargo build --release
```

The compiler binary is built at `./target/release/qedc` (or `target\release\qedc.exe` on Windows).

The integration tests need libcurl headers and libraries. Use `libcurl4-openssl-dev` on Ubuntu or `mingw-w64-ucrt-x86_64-curl` with MSYS2 UCRT64 on Windows. The macOS SDK includes libcurl.

```bash
cargo test
```

[CI](.github/workflows/ci.yml) runs on every push and pull request on Linux x86_64, macOS ARM64 and Windows x86_64. It treats Rust compiler warnings as errors, runs the test suite, builds the release compiler and exercises strict verification, QED tests, C interop and the XOR example.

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

Use `net.get` for text and `net.get_bytes` for binary responses up to 4 MiB. For larger files, `net.download` streams to disk. It replaces the destination only after a successful 2xx transfer.

```qed
import net;
import bytes;

fn save(url: str, path: str) -> bool {
    let r = net.get_bytes(url);
    return r.ok() && bytes.write_file(path, r.body);
}
```

[Download a file](examples/web_client/download.qed) with `qedc run examples/web_client/download.qed --strict -- URL OUTPUT`. The [binary HTTP guide](GUIDE.md#binary-http) also covers POST and multipart uploads.

For a JSON API, combine `net` with `url` and `json`.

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

## Files, paths, clocks and random selection

[Pick a directory entry](examples/pick_entry/main.qed) with `qedc run examples/pick_entry/main.qed --strict -- std`. The example combines `fs.list_dir`, `random.range` and `path.join`. Use `time.monotonic_ms()` for elapsed time or `time.iso_utc(time.unix())` for a timestamp. See the [standard library guide](GUIDE.md#files-paths-time-and-random-selection) for edge cases.

## Larger programs

- [Chess](examples/chess/README.md): a UCI engine with bitboards and a transposition table.
- [gzip](examples/gzip/README.md): packs and unpacks real `.gz` files.
- [Word indexer](examples/indexer/README.md): finds words in a folder with several threads.
- [SQL database](examples/database/README.md): B-trees on disk, a write-ahead log with crash recovery and a shell.
- [HTTP server](examples/server/README.md): keep-alive, worker threads, closures as handlers, JSON and clean shutdown.
- [Path tracer](examples/raytracer/README.md): renders OBJ scenes to PNG.
- [Rill](examples/rill/README.md): a scripting language with a bytecode machine and garbage collector.

## GPU graphics and compute

The optional [gpu package](packages/gpu/README.md) supports Metal on Apple Silicon running macOS 13 or later. The [wave demo](examples/gpu/main.qed) updates a grid in a compute shader and draws it directly from the same GPU buffer.

```bash
qedc run examples/gpu/main.qed       # animated mesh, Esc to close
qedc run examples/gpu/compute.qed    # square four numbers without opening a window
qedc run examples/gpu/binary.qed     # steer two particle disks with the mouse
qedc run examples/evolution/main.qed # observe neural evolution in a living pond
qedc run examples/terminal/main.qed  # a complete terminal emulator
```

In [Binary](examples/gpu/binary.qed), click for a shockwave or hold and drag to pull the particles into a vortex. Add `-- --stress` to raise the particle count from 2,097,152 to 8,388,608.

In [Evolution](examples/evolution/README.md), select a fish to follow its family and inspect its neural network. Add `-- --seed 77 --stats 120` to simulate two minutes without opening a window.

[Lemma](examples/terminal/README.md) is a GPU terminal with tabs, true color, emoji and scrollback. Its parser and screen are strictly verified QED code. Run `examples/terminal/bundle.sh` to build a macOS app.

## CLI

```bash
qedc new    <name> [--lib]
qedc init   [--lib]
qedc run    [file.qed] [extra.c ...] [--strict] [--safe] [--target <t>] [-- <args...>]
qedc build  [file.qed] [extra.c ...] [-o <out>] [--strict] [--safe] [--target <t>]
qedc test   [file.qed] [extra.c ...] [--strict] [--safe] [--filter <text>]
qedc verify [file.qed] [--strict] [--json] [--facts [<file>:]<line>]
qedc asm    [file.qed] [--target <t>] [--strict] [--safe]
qedc runtime  # C file to link with the output of qedc asm
qedc spec   # compact language specification for LLMs
```

Targets (`--target`): `arm64-macos`, `x86_64-linux`, `x86_64-windows` (`win64`). Auto-detected by default.

## Highlights

- **Formal Verification** — `requires`, `ensures`, `invariant`, `prove`, div-by-zero, slice bounds & null-deref checks with concrete counterexamples. `--strict` requires a static proof for every one of them; `assert` stays a runtime check.
- **Zero-GC Memory** — lexical RAII auto-drop, `own` fields/params, `move`, `defer`, O(1) `arena` bump allocator, static UAF/double-free/escape checks.
- **Native Speed** — programs are compiled through C at `-O3` by the system compiler. `--backend asm` selects qedc's own code generator, and `-g` adds QED lines for `lldb` and `gdb`.
- **Everyday Language** — generics, tuples, enums with payloads and `match`, interfaces (static bounds and values), closures, `?` for errors, narrow numbers (`i8` to `u32`, `f32`).
- **Threads** — `std/thread` with mutexes, atomics, channels and parallel loops. The compiler rejects data races between QED threads.
- **Direct C FFI** — `extern fn` (also variadic), `extern struct` with the C layout, QED functions as C callbacks, `.c` and `.m` files compiled in parallel and cached, `-l<lib>` / `-framework <Name>`.
- **Release Hardening (`--safe`)** — control-flow flattening, opaque predicates, MBA constants, encrypted strings, symbol stripping, stack/heap zeroing.
- **Standard Library** — `std/math`, `std/str`, `std/strbuf`, `std/fmt`, `std/bytes`, `std/fs`, `std/io`, `std/path`, `std/os` (environment, running programs), `std/time`, `std/random`, `std/vec` (`Vec<T>`), `std/map`, `std/set`, `std/sort`, `std/list` (`map`, `filter`, `each`), `std/url`, `std/json`, `std/net` (HTTP/HTTPS via libcurl), `std/thread`, `std/option`, `std/result`, plus short single-segment imports.
- **LLM Tooling** — `qedc spec` and structured `--json` diagnostics (`code`, `file`, `line`, `col`, `hint`, `counterexample`).

## Documentation

See [`GUIDE.md`](GUIDE.md) for the complete language reference (types, memory/ownership rules, formal verification, `qed.toml`, C FFI, standard library, `--safe`, and error codes). [`CHANGELOG.md`](CHANGELOG.md) lists what changed.

## License

[Apache-2.0](LICENSE)
