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

QED was slower in these places. The changes to maps, small objects and stepped
loops in the next section came later and are not measured on this machine:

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

## On an Apple M5 Pro

macOS 27, Apple clang 21, Go 1.27.5, 21 interleaved rounds. "Before" is commit
e402357. Other programs kept the machine busy (load 40 to 94 on 18 CPUs), so the
wall times, with their range, say little and the first three columns are CPU time
in ms. For Go these include the garbage collector on other threads: compare
`trees` by wall time.

| Program | Before | QED | Go | Before, wall | QED, wall | Go, wall | Before, MB | QED, MB | Go, MB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| fannkuch | 124 | 123 | 135 | 156 (126–262) | 146 (131–290) | 169 (136–294) | 2 | 2 | 4 |
| json | 139 | 140 | 332 | 152 (142–182) | 155 (141–197) | 347 (324–428) | 64 | 64 | 88 |
| lines | 224 | 204 | 220 | 274 (235–358) | 246 (216–444) | 235 (209–328) | 2 | 3 | 11 |
| map_int | 237 | 239 | 455 | 364 (238–920) | 382 (259–947) | 596 (480–1874) | 72 | 73 | 52 |
| map_str | 536 | 407 | 644 | 642 (498–1131) | 483 (393–681) | 750 (654–1158) | 28 | 34 | 22 |
| matmul | 271 | 272 | 275 | 319 (286–412) | 308 (282–380) | 314 (286–400) | 14 | 14 | 18 |
| nbody | 180 | 177 | 198 | 216 (179–366) | 201 (183–348) | 228 (196–263) | 2 | 2 | 4 |
| output | 53 | 54 | 82 | 74 (57–205) | 76 (62–203) | 109 (82–209) | 2 | 2 | 10 |
| particles | 100 | 100 | 228 | 111 (106–141) | 116 (100–177) | 239 (204–293) | 27 | 25 | 43 |
| println | 69 | 69 | 454 | 167 (78–321) | 191 (78–450) | 972 (701–1519) | 2 | 2 | 10 |
| sieve | 292 | 258 | 261 | 448 (376–655) | 458 (350–616) | 425 (282–778) | 49 | 49 | 53 |
| sorting | 124 | 124 | 348 | 173 (146–263) | 173 (150–250) | 489 (394–920) | 64 | 63 | 63 |
| spectral | 120 | 120 | 125 | 136 (124–274) | 135 (124–234) | 140 (132–208) | 2 | 2 | 4 |
| strings | 151 | 152 | 226 | 160 (151–190) | 162 (154–186) | 233 (208–272) | 24 | 27 | 22 |
| trees | 804 | 483 | 1586 | 859 (781–984) | 515 (484–617) | 888 (750–1308) | 18 | 18 | 43 |

- `map_str`: the map keeps the length and the first bytes of each key in one array
  and compares texts of up to 15 bytes there. That costs the extra memory.
- `trees`: the memory of a freed node goes to the next one without `malloc`.
- `sieve`: loops with a variable step are no longer unrolled. A tie with Go.
- `fannkuch`, `matmul`, `nbody`, `particles`, `println`, `sorting`, `spectral` and
  `strings` have the same machine code as before.
