# Rill

A small scripting language: lexer, parser, checker, bytecode compiler, stack machine with its own garbage collector, regular expressions and an interactive mode.

```sh
qedc build examples/rill/main.qed -lm -o rill
./rill                          # the interactive mode
./rill script.rill arguments    # run a script
./rill --check script.rill      # only look for mistakes
qedc test examples/rill/main.qed -lm
```

```rust
struct Point { x: int, y: int,
    fn plus(self, o: Point) -> Point { return Point { x: self.x + o.x, y: self.y + o.y }; }
}

fn counter() {
    let n = 0;
    return fn(by) { n += by; return n; };
}

let words = "the cat and the dog".split(" ");
let counts = {};
for w in words { counts[w] = counts.get(w, 0) + 1; }
for word, n in counts { println("${word}: ${n}"); }

let mail = regex("([a-z]+)@([a-z.]+)");
println(mail.find("write to ann@home.com").groups);
println(try(fn() { return [1][5]; }).error);
```

Types are optional. Where they are written or follow from a value, mistakes are found before the script starts, all in one run:

```
error: argument 1 of 'area' is int, but this is str
  --> shapes.rill:5:23
   |
 5 | println(area(2), area("a", 2));
   |                       ^
```

| Folder | Contents |
| --- | --- |
| `syntax/` | Tokens, the syntax tree, parser |
| `check/` | Which variable a name means, what closures capture, types and argument counts |
| `code/` | Instructions and the compiler to them |
| `vm/` | Values, tables, the heap with mark and sweep, the machine |
| `regex/` | Pattern compiler and a matcher that follows all paths at once, so no pattern takes exponential time |
| `lib/` | Functions and methods that scripts can call |

`tests/compare.py path/to/rill --cases 1000` makes random programs and compares every result with an evaluator written in Python.

## Limits

- 200,000 nested calls, 50 nested callbacks (`map`, `sort_by`, `try`), brackets and blocks 200 deep, 500 operators in a row. Beyond that there is an error, not a crash.
- Integers have 64 bits and wrap around. Strings are bytes; `len` and indexes count bytes.
- When an optional part is repeated, as in `((a)?|b)+`, a regular expression can match more than in Python or Perl.
- There are no modules, no files and no threads.
