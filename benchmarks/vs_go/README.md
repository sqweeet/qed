# QED next to Go

Fifteen programs with the same algorithm and the same checked output in QED and
Go, six of them also in C. `run.py` builds and times them:

```sh
python3 benchmarks/vs_go/run.py --rounds 7
python3 benchmarks/vs_go/run.py map_str json --before OLD_QEDC --before-std OLD_STD
```

Times are medians in ms on an Intel Xeon at 2.90 GHz (4 virtual CPUs), Linux
6.1, gcc 15.2 and Go 1.27.5. "Before" is the compiler at commit d0bb39a.

| Program | Before | QED | Go | C |
|---|---:|---:|---:|---:|
| fannkuch | 182 ± 0 | 182 ± 0 | 205 ± 0 | 189 ± 0 |
| json | 318 ± 28 | 289 ± 4 | 629 ± 9 |  |
| lines | 170 ± 0 | 175 ± 2 | 176 ± 2 |  |
| map_int | 225 ± 10 | 222 ± 9 | 483 ± 54 |  |
| map_str | 346 ± 11 | 362 ± 38 | 267 ± 8 |  |
| matmul | 448 ± 5 | 225 ± 3 | 346 ± 3 | 118 ± 6 |
| nbody | 299 ± 1 | 299 ± 1 | 405 ± 2 | 284 ± 2 |
| output | 1075 ± 9 | 86 ± 1 | 137 ± 1 |  |
| particles | 240 ± 2 | 226 ± 2 | 370 ± 8 |  |
| println | 87 ± 1 | 89 ± 0 | 1440 ± 33 |  |
| sieve | 536 ± 6 | 541 ± 22 | 530 ± 7 | 543 ± 29 |
| sorting | 238 ± 8 | 227 ± 5 | 590 ± 4 |  |
| spectral | 189 ± 1 | 190 ± 1 | 222 ± 3 | 190 ± 1 |
| strings | 288 ± 4 | 276 ± 2 | 386 ± 4 |  |
| trees | 1883 ± 18 | 1705 ± 14 | 1396 ± 36 | 1720 ± 21 |

Each cell is the median of 11 rounds and the median distance from it.

The geometric mean is 1.60 times the speed of Go, but the `println` row flatters
QED: Go's `fmt.Println` writes every line at once, while QED's `println` buffers.
That row compares defaults, not generated code. **Without it the mean is 1.36.**
`output` buffers on both sides. Next to C, QED takes about 11% more time over the
six programs that have a C version, and all of that is `matmul`.

QED is slower than Go in these places:

- `map_str`, 36% more time: a QED map owns a copy of each key and reads it on
  every lookup. Go shares the text with the caller and stops at equal pointers.
- `trees`, 22% more time: the time goes to malloc and free, as in C. Go's
  allocator is faster.
- `sieve`, 2% more time, and `lines`, 1% less: both are ties within the spread.
- Build time of programs that use much of std: `json` takes 586 ms and Go 136 ms,
  `lines` 416 and 124, `sorting` 324 and 115. Most of it is the C compiler at -O3.
- Memory of `map_int` (52 MB, Go 45) and `map_str` (27 MB, Go 20).

QED is slower than C in `matmul`, by a factor of 1.9.

Against the compiler before this work, `lines` takes 3% more time. `map_str` moves
within its spread. Six programs gained 4 to 5 KB of binary.

QED's binaries are 25 to 53 KB and Go's 2.0 to 3.8 MB. QED links the C library of
the system and Go brings its runtime along, so this does not compare equal contents.
