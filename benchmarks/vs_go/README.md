# QED next to Go

Fifteen programs with the same algorithm and the same checked output in QED and
Go, six of them also in C. `run.py` builds and times them:

```sh
python3 benchmarks/vs_go/run.py --rounds 7
python3 benchmarks/vs_go/run.py map_str json --before OLD_QEDC --before-std OLD_STD
```

Times are medians in ms on an Intel Xeon at 2.90 GHz (2 virtual CPUs), Linux
6.1, gcc 15.2 and Go 1.27.5. "Before" is the compiler at commit d0bb39a.

| Program | Before | QED | Go | C |
|---|---:|---:|---:|---:|
| fannkuch | 182 | 183 | 205 | 189 |
| json | 285 | 287 | 655 |  |
| lines | 175 | 179 | 190 |  |
| map_int | 208 | 211 | 411 |  |
| map_str | 355 | 316 | 285 |  |
| matmul | 438 | 218 | 337 | 112 |
| nbody | 298 | 300 | 404 | 288 |
| output | 1049 | 85 | 135 |  |
| particles | 224 | 212 | 360 |  |
| println | 86 | 88 | 1413 |  |
| sieve | 413 | 437 | 416 | 438 |
| sorting | 217 | 211 | 583 |  |
| spectral | 190 | 189 | 220 | 190 |
| strings | 287 | 274 | 377 |  |
| trees | 1870 | 1690 | 1640 | 1722 |

The geometric mean is 1.65 times the speed of Go. Without `println` it is 1.40:
Go's `fmt.Println` does not buffer and QED's `println` does, so that row compares
defaults. `output` buffers on both sides.

QED is slower in these places:

- `map_str`: a QED map owns a copy of each key and reads it on every lookup. Go
  shares the text with the caller and stops at equal pointers.
- `trees`: the time goes to malloc and free, as in C. Go was 3% faster here and 20% in an
  earlier run on the same machine.
- `sieve`: 5% behind, less than the spread between runs.
- Build time of programs that use much of std, see below.

## Build times

```sh
python3 benchmarks/vs_go/build.py json map_str --before OLD_QEDC
```

Medians of 7 rounds in ms on the same machine with 4 processors. "First" starts with an
empty cache, "new" had another program with the same imports built before, "again"
changes nothing and "edit" changes one number. `--quick` compiles like `qedc run`
and `qedc test`. "Before" is commit 481764c.

| Program | Compiler | First | New | Again | Edit |
|---|---|---:|---:|---:|---:|
| json | before | 632 | 602 | 604 | 621 |
| json | `qedc build` | 578 | 587 | 81 | 578 |
| json | `qedc build --quick` | 488 | 193 | 81 | 195 |
| json | Go | 4787 | 167 | 160 | 164 |
| lines | before | 436 | 440 | 434 | 430 |
| lines | `qedc build` | 414 | 416 | 96 | 411 |
| lines | `qedc build --quick` | 416 | 200 | 97 | 199 |
| lines | Go | 3823 | 147 | 113 | 138 |
| map_str | before | 282 | 245 | 242 | 238 |
| map_str | `qedc build` | 262 | 228 | 45 | 231 |
| map_str | `qedc build --quick` | 288 | 132 | 45 | 129 |
| map_str | Go | 3802 | 125 | 112 | 121 |
| sorting | before | 317 | 315 | 320 | 320 |
| sorting | `qedc build` | 310 | 310 | 43 | 311 |
| sorting | `qedc build --quick` | 317 | 143 | 45 | 143 |
| sorting | Go | 3804 | 161 | 113 | 152 |
| strings | before | 275 | 215 | 214 | 217 |
| strings | `qedc build` | 268 | 208 | 51 | 206 |
| strings | `qedc build --quick` | 272 | 148 | 51 | 147 |
| strings | Go | 3850 | 129 | 118 | 132 |
| println | before | 236 | 35 | 36 | 36 |
| println | `qedc build` | 249 | 38 | 19 | 37 |
| println | `qedc build --quick` | 242 | 38 | 19 | 38 |
| println | Go | 4367 | 144 | 127 | 137 |

A program from `--quick` may be slower: up to 7% was seen in `lines` and 3% in
`output`, while `json` was 10% faster. The table at the top is for `qedc build`.

## Where `trees` and `map_str` lose time

`trees` spends its time in glibc. With `GLIBC_TUNABLES=glibc.malloc.tcache_count=30000`
it takes 956 instead of 1687 ms, because each thread then keeps more freed blocks.
The variable works for any program on Linux and needs no other build.

`map_str` waits for memory: the table, the entry, the text of the key and the
value are four places, and Go needs two, because a map shares the text with the
caller and keeps the value next to the key. A C model that keeps the address of the
key in the table was 8 to 10% faster, less than the spread of this program.
