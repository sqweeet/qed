# QED next to Go

Fifteen programs with the same algorithm and the same checked output in QED and
Go, six of them also in C. `run.py` builds and times them:

```sh
python3 benchmarks/vs_go/run.py --rounds 7
python3 benchmarks/vs_go/run.py map_str json --before OLD_QEDC --before-std OLD_STD
```

The numbers below are from GitHub runners with ubuntu-24.04, 4 CPUs, gcc 13.3 and
Go 1.26.11. All compilers ran on the same machine in turn, 21 rounds. Times are
medians in ms, and ± is the median deviation from them. The versions of QED are:

- 47f9077: `main` on 2027-01-02. It calls itself 0.2.0 and is 146 commits after that release.
- 0.3: commit e18a982.
- 0.4: commit 387ef81.

The released 0.2.0 (tag v0.2.0) is not in the tables, because these programs use later
syntax and library functions: it builds only `println`, which took 137 ms on an EPYC
9V74, against 85 ms with 47f9077, 90 ms with 0.4 and 1303 ms in Go (7 rounds).

## Wall time

Intel Xeon Platinum 8573C:

| Program | 47f9077 | 0.3 | 0.4 | Go | C |
|---|---:|---:|---:|---:|---:|
| fannkuch | 199 ± 0.4 | 200 ± 0.3 | 198 ± 0.3 | 231 ± 0.6 | 202 ± 0.2 |
| json | 288 ± 2.4 | 291 ± 1.0 | 263 ± 2.5 | 856 ± 1.4 |  |
| lines | 237 ± 0.5 | 240 ± 0.5 | 217 ± 0.8 | 181 ± 0.9 |  |
| map_int | 220 ± 1.5 | 223 ± 1.8 | 220 ± 2.3 | 380 ± 9.9 |  |
| map_str | 343 ± 5.5 | 328 ± 11.4 | 264 ± 12.8 | 286 ± 6.5 |  |
| matmul | 430 ± 1.2 | 332 ± 2.1 | 331 ± 1.5 | 345 ± 2.0 | 111 ± 0.4 |
| nbody | 302 ± 0.3 | 302 ± 0.2 | 302 ± 0.3 | 460 ± 0.4 | 275 ± 0.7 |
| output | 1011 ± 1.7 | 80.0 ± 0.2 | 80.5 ± 0.1 | 145 ± 0.8 |  |
| particles | 260 ± 2.4 | 248 ± 2.2 | 247 ± 2.6 | 369 ± 7.2 |  |
| println | 91.0 ± 0.3 | 89.0 ± 0.2 | 94.8 ± 0.4 | 719 ± 3.2 |  |
| sieve | 323 ± 20.8 | 323 ± 12.6 | 323 ± 13.2 | 327 ± 20.3 | 325 ± 16.9 |
| sorting | 245 ± 4.6 | 231 ± 3.5 | 234 ± 3.6 | 607 ± 2.6 |  |
| spectral | 216 ± 0.2 | 216 ± 0.1 | 216 ± 0.1 | 218 ± 0.2 | 216 ± 0.2 |
| strings | 319 ± 2.0 | 297 ± 1.7 | 297 ± 1.3 | 386 ± 2.0 |  |
| trees | 1376 ± 10.5 | 1249 ± 21.4 | 970 ± 19.1 | 2095 ± 22.3 | 1239 ± 23.9 |

In the geometric mean QED 0.4 is 1.62 times as fast as Go, 0.3 was 1.56 times and 47f9077
1.27 times. Without `println` it is 1.45: Go's `fmt.Println` does not buffer and
QED's `println` does, so that row compares defaults. `output` buffers on both sides.
A second runner with the same processor gave the same picture.

AMD EPYC 9V74:

| Program | 47f9077 | 0.3 | 0.4 | Go | C |
|---|---:|---:|---:|---:|---:|
| fannkuch | 155 ± 0.6 | 152 ± 0.3 | 154 ± 0.3 | 188 ± 0.3 | 173 ± 0.1 |
| json | 249 ± 0.7 | 242 ± 1.1 | 230 ± 0.6 | 653 ± 7.5 |  |
| lines | 202 ± 0.5 | 202 ± 0.5 | 185 ± 0.8 | 152 ± 0.6 |  |
| map_int | 178 ± 8.1 | 181 ± 7.9 | 176 ± 7.9 | 389 ± 24.3 |  |
| map_str | 280 ± 24.4 | 272 ± 17.4 | 207 ± 14.3 | 212 ± 7.8 |  |
| matmul | 354 ± 0.5 | 267 ± 0.9 | 266 ± 0.4 | 267 ± 0.6 | 63.7 ± 0.2 |
| nbody | 308 ± 0.2 | 308 ± 0.2 | 308 ± 0.1 | 362 ± 0.2 | 286 ± 0.1 |
| output | 742 ± 1.5 | 72.6 ± 0.1 | 72.9 ± 0.1 | 129 ± 0.5 |  |
| particles | 216 ± 2.5 | 206 ± 1.7 | 206 ± 1.2 | 303 ± 14.6 |  |
| println | 79.7 ± 0.2 | 78.9 ± 0.2 | 83.5 ± 0.3 | 1224 ± 2.9 |  |
| sieve | 185 ± 3.4 | 186 ± 2.5 | 187 ± 2.6 | 190 ± 2.4 | 187 ± 2.6 |
| sorting | 175 ± 0.5 | 165 ± 1.6 | 164 ± 1.3 | 474 ± 2.0 |  |
| spectral | 200 ± 0.3 | 200 ± 0.2 | 200 ± 0.3 | 205 ± 0.5 | 203 ± 0.4 |
| strings | 276 ± 1.7 | 255 ± 1.3 | 254 ± 2.0 | 330 ± 3.7 |  |
| trees | 1094 ± 10.2 | 996 ± 24.8 | 601 ± 11.6 | 1639 ± 17.1 | 1043 ± 21.9 |

Here the means are 1.71 for 0.4, 1.61 for 0.3 and 1.32 for 47f9077, and 1.47 for 0.4 without
`println`.

## CPU time and memory

The same rounds on the Intel Xeon. The garbage collector of Go works on other
threads, so its CPU time can be far above its wall time. Memory is the peak.

| Program | 47f9077 | 0.3 | 0.4 | Go | C | 0.4, MB | Go, MB |
|---|---:|---:|---:|---:|---:|---:|---:|
| fannkuch | 198 ± 0.5 | 200 ± 0.3 | 198 ± 0.3 | 232 ± 0.7 | 202 ± 0.2 | 1 | 2 |
| json | 287 ± 2.4 | 291 ± 1.0 | 263 ± 2.5 | 925 ± 2.0 |  | 64 | 79 |
| lines | 237 ± 0.7 | 240 ± 0.5 | 217 ± 0.8 | 206 ± 1.2 |  | 2 | 8 |
| map_int | 220 ± 1.5 | 223 ± 1.9 | 220 ± 2.4 | 385 ± 9.0 |  | 39 | 44 |
| map_str | 342 ± 5.3 | 328 ± 11.3 | 264 ± 12.9 | 318 ± 6.4 |  | 27 | 19 |
| matmul | 430 ± 1.3 | 332 ± 2.1 | 331 ± 1.7 | 348 ± 2.1 | 111 ± 0.3 | 13 | 15 |
| nbody | 302 ± 0.2 | 302 ± 0.2 | 302 ± 0.2 | 462 ± 0.6 | 275 ± 0.6 | 2 | 2 |
| output | 1011 ± 1.7 | 79.9 ± 0.1 | 80.4 ± 0.1 | 152 ± 1.1 |  | 1 | 7 |
| particles | 260 ± 1.9 | 248 ± 2.2 | 247 ± 2.6 | 607 ± 15.0 |  | 19 | 36 |
| println | 90.8 ± 0.4 | 88.8 ± 0.2 | 94.7 ± 0.4 | 730 ± 4.2 |  | 1 | 7 |
| sieve | 323 ± 20.8 | 323 ± 12.8 | 323 ± 13.4 | 328 ± 20.1 | 325 ± 16.7 | 49 | 50 |
| sorting | 245 ± 4.6 | 231 ± 3.6 | 234 ± 3.6 | 610 ± 2.5 |  | 61 | 60 |
| spectral | 216 ± 0.2 | 216 ± 0.1 | 216 ± 0.1 | 219 ± 0.2 | 216 ± 0.1 | 2 | 2 |
| strings | 319 ± 2.0 | 297 ± 1.7 | 296 ± 1.3 | 465 ± 4.2 |  | 17 | 17 |
| trees | 1376 ± 10.3 | 1249 ± 21.6 | 970 ± 19.1 | 4088 ± 22.6 | 1239 ± 24.1 | 33 | 36 |

`trees` takes 33 MB with every version of QED and `map_str` 27 MB. `map_int` took 51
MB before 0.4, and `json` took 78 MB with 47f9077.

`trees` is faster in 0.4 because the memory of a dropped node goes to the next one
without `malloc`. Programs with threads, sockets or C functions of their own do not get
that. For those glibc has a setting that helps on Linux without a new build:
`GLIBC_TUNABLES=glibc.malloc.tcache_count=30000` cut `trees` from 1687 to 956 ms with a
compiler from before 0.4, on another machine.

## Where QED is slower

- `lines` is slower than Go: 19% by wall time on the Xeon and 22% on the EPYC, 5% and
  10% by CPU time. It was 32% before 0.4.
- `map_str` needs 8 MB more than Go. On the EPYC its lead over Go is smaller than
  the spread, and on an EPYC 9V45 an earlier build of 0.4 was 4% behind Go.
- `matmul`, `sieve` and `spectral` are close to Go: 4%, 1% and 1% ahead on the Xeon. C is
  three times as fast as both in `matmul`.
- `println` became 6% slower from 0.3 to 0.4 on all three runners: about 5 ns for a
  line. The cause is not known.
- Builds of most programs after an edit, see below.

## Build times

Wall time in ms on the same Intel Xeon, 7 rounds. "First" starts with an empty cache,
"again" changes nothing and "edit" changes one number. `--quick` compiles like
`qedc run` and `qedc test`. `server` is examples/server, and bench/server.go for
Go. Its source grew from 1,096 to 1,522 lines from 0.3 to 0.4, so one row has
the server of 0.3 with the compiler of 0.4.

| Program | Compiler | First | Again | Edit |
|---|---|---:|---:|---:|
| json | 47f9077 | 633 ± 6 | 587 ± 1 | 585 ± 0 |
| json | 0.3 | 641 ± 3 | 593 ± 3 | 590 ± 2 |
| json | 0.4 | 659 ± 5 | 93 ± 0 | 590 ± 4 |
| json | 0.4 `--quick` | 820 ± 11 | 95 ± 1 | 211 ± 3 |
| json | Go | 5239 ± 74 | 146 ± 1 | 159 ± 1 |
| server | 0.3 | 2698 ± 16 | 2533 ± 19 | 2544 ± 17 |
| server | 0.4 | 2852 ± 20 | 659 ± 18 | 2656 ± 27 |
| server | 0.4 `--quick` | 2775 ± 13 | 651 ± 6 | 784 ± 15 |
| server | 0.4, the server of 0.3 | 2504 ± 52 | 505 ± 15 | 2373 ± 45 |
| server | Go | 12248 ± 78 | 366 ± 6 | 432 ± 1 |
| lines | 47f9077 | 452 ± 3 | 409 ± 1 | 410 ± 2 |
| lines | 0.3 | 488 ± 3 | 436 ± 2 | 436 ± 2 |
| lines | 0.4 | 494 ± 6 | 115 ± 1 | 427 ± 2 |
| lines | 0.4 `--quick` | 998 ± 6 | 117 ± 1 | 219 ± 1 |
| lines | Go | 4948 ± 27 | 137 ± 2 | 170 ± 4 |
| map_str | 47f9077 | 225 ± 1 | 224 ± 0 | 224 ± 0 |
| map_str | 0.3 | 265 ± 1 | 244 ± 1 | 244 ± 1 |
| map_str | 0.4 | 247 ± 2 | 52 ± 0 | 240 ± 1 |
| map_str | 0.4 `--quick` | 862 ± 11 | 52 ± 1 | 134 ± 1 |
| map_str | Go | 4716 ± 7 | 128 ± 1 | 142 ± 2 |
| sorting | 47f9077 | 270 ± 1 | 269 ± 1 | 269 ± 1 |
| sorting | 0.3 | 288 ± 1 | 285 ± 0 | 285 ± 1 |
| sorting | 0.4 | 280 ± 2 | 48 ± 0 | 277 ± 1 |
| sorting | 0.4 `--quick` | 331 ± 2 | 48 ± 0 | 141 ± 0 |
| sorting | Go | 4758 ± 13 | 130 ± 1 | 181 ± 1 |
| strings | 47f9077 | 242 ± 1 | 202 ± 1 | 203 ± 1 |
| strings | 0.3 | 281 ± 7 | 211 ± 1 | 211 ± 0 |
| strings | 0.4 | 306 ± 5 | 59 ± 0 | 202 ± 1 |
| strings | 0.4 `--quick` | 316 ± 1 | 59 ± 1 | 149 ± 1 |
| strings | Go | 4726 ± 35 | 128 ± 2 | 144 ± 1 |
| println | 47f9077 | 200 ± 2 | 35 ± 0 | 35 ± 0 |
| println | 0.3 | 222 ± 0 | 36 ± 0 | 36 ± 0 |
| println | 0.4 | 217 ± 1 | 22 ± 0 | 39 ± 0 |
| println | 0.4 `--quick` | 217 ± 1 | 22 ± 0 | 39 ± 0 |
| println | Go | 4616 ± 12 | 128 ± 2 | 137 ± 1 |

- The first build is faster than that of Go in every program, because Go compiles
  its library.
- After an edit Go is faster in `json`, `server`, `lines` and `strings`, also than `--quick`.
  For the server it is 432 ms against 784 ms with `--quick` and 2,656 ms without.
- A build without a change is faster than with Go in the small programs, and slower
  in `server`: 659 ms against 366 ms.
- The first build with `--quick` can take longer than without: 862 ms against 247 ms in
  `map_str` and 998 ms against 494 ms in `lines`.
- First builds of 0.4 take longer than those of 47f9077: 4% in `json`, 9% in `lines` and
  26% in `strings` (9%, 14% and 7% on the EPYC).
- Without `--quick` a build after an edit is no faster than before 0.4.

A program from `--quick` may be slower: 6% in `strings` and 5% in `lines` on the Xeon,
4% to 6% in both on the EPYC. The tables at the top are for `qedc build`.
`build.py` measures such builds, and also a program whose imports are in the cache:

```sh
python3 benchmarks/vs_go/build.py json map_str --before OLD_QEDC
```

## On an Apple M5 Pro

macOS 27, Apple clang 21, Go 1.27.5, 21 interleaved rounds. "Before" is commit
e402357 and "QED" is 4363bb5, both on the way to 0.4. The finished 0.4 was not
measured on a Mac. Other programs kept the machine busy (load 15 to 31 on 18 CPUs), so the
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
