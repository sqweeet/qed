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

QED was slower in these places. The changes to maps and
small objects came later: the next sections measure them on other machines.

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

## On a GitHub runner

ubuntu-24.04 with 4 CPUs of an AMD EPYC 9V45, gcc 13.3 and Go 1.26.11, 15
rounds, wall time in ms. "Before" is commit e402357. The median deviation is
below 4% of the time, for `map_str` 6%.

| Program | Before | QED | Go | C | Before, MB | QED, MB | Go, MB |
|---|---:|---:|---:|---:|---:|---:|---:|
| fannkuch | 160 | 160 | 181 | 173 | 1 | 1 | 2 |
| json | 175 | 166 | 488 |  | 64 | 64 | 79 |
| lines | 144 | 132 | 120 |  | 2 | 2 | 8 |
| map_int | 148 | 144 | 239 |  | 51 | 39 | 45 |
| map_str | 182 | 142 | 136 |  | 27 | 27 | 20 |
| matmul | 251 | 252 | 186 | 53 | 13 | 13 | 15 |
| nbody | 233 | 233 | 321 | 220 | 2 | 2 | 2 |
| output | 56 | 56 | 106 |  | 2 | 2 | 7 |
| particles | 152 | 153 | 233 |  | 19 | 19 | 36 |
| println | 64 | 64 | 1031 |  | 1 | 1 | 7 |
| sieve | 146 | 146 | 148 | 145 | 49 | 49 | 50 |
| sorting | 139 | 140 | 388 |  | 61 | 61 | 60 |
| spectral | 148 | 146 | 148 | 147 | 2 | 2 | 2 |
| strings | 177 | 176 | 231 |  | 17 | 17 | 17 |
| trees | 664 | 421 | 1276 | 678 | 33 | 33 | 36 |

QED is 1.69 times as fast as Go in the geometric mean, and was 1.59 times as fast
before. Go is still faster in `lines`, `matmul` and `map_str`. The last one depends
on the machine: on another runner, an Intel Xeon 6975P-C, an almost final version
of the same change took 214 ms, Go 249 and the compiler before 272.

## On an Apple M5 Pro

macOS 27, Apple clang 21, Go 1.27.5, 21 interleaved rounds. "Before" is commit
e402357. Other programs kept the machine busy (load 15 to 31 on 18 CPUs), so the
wall times, with their range, say little and the first three columns are CPU time
in ms. For Go these include the garbage collector on other threads: compare
`trees` by wall time.

| Program | Before | QED | Go | Before, wall | QED, wall | Go, wall | Before, MB | QED, MB | Go, MB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| fannkuch | 120 | 119 | 127 | 123 (119–132) | 123 (120–127) | 131 (125–140) | 2 | 2 | 4 |
| json | 103 | 103 | 257 | 105 (102–115) | 107 (104–116) | 233 (223–246) | 64 | 64 | 82 |
| lines | 158 | 146 | 149 | 160 (142–189) | 150 (133–159) | 131 (88–181) | 2 | 3 | 11 |
| map_int | 182 | 181 | 339 | 189 (174–207) | 184 (168–212) | 348 (298–380) | 73 | 73 | 54 |
| map_str | 318 | 241 | 401 | 324 (273–490) | 247 (216–355) | 393 (334–486) | 27 | 33 | 23 |
| matmul | 209 | 212 | 215 | 213 (191–234) | 217 (199–234) | 218 (195–230) | 14 | 14 | 18 |
| nbody | 166 | 166 | 171 | 170 (169–176) | 170 (168–171) | 174 (163–190) | 2 | 2 | 4 |
| output | 44 | 43 | 79 | 47 (43–52) | 48 (43–53) | 82 (76–86) | 2 | 2 | 11 |
| particles | 72 | 72 | 222 | 76 (71–100) | 75 (72–136) | 147 (140–175) | 27 | 27 | 38 |
| println | 62 | 62 | 458 | 89 (66–280) | 89 (64–244) | 670 (613–862) | 2 | 2 | 10 |
| sieve | 246 | 244 | 226 | 264 (237–303) | 255 (232–309) | 238 (214–268) | 49 | 49 | 53 |
| sorting | 107 | 106 | 327 | 122 (105–288) | 118 (102–149) | 367 (317–460) | 63 | 63 | 63 |
| spectral | 118 | 118 | 122 | 132 (120–205) | 135 (124–217) | 136 (129–248) | 2 | 2 | 4 |
| strings | 147 | 146 | 218 | 166 (145–233) | 159 (145–228) | 253 (189–342) | 23 | 25 | 22 |
| trees | 770 | 458 | 1480 | 844 (793–1052) | 503 (468–567) | 917 (759–1019) | 18 | 18 | 42 |

- `map_str`: the map keeps the length and the first bytes of each key in one array
  and compares texts of up to 15 bytes there. That costs the extra memory.
- `trees`: the memory of a freed node goes to the next one without `malloc`.
- `lines`: Go needs less wall time, but its spread is large (88 to 181 ms).
- `sieve`: Go is 8% faster. The C compiler unrolls the loop that crosses out multiples,
  which does not pay for long steps.
- `fannkuch`, `matmul`, `nbody`, `particles`, `println`, `sieve`, `sorting`,
  `spectral` and `strings` have the same machine code as before.
