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
| fannkuch | 183 | 184 | 209 | 190 |
| json | 289 | 292 | 630 |  |
| lines | 171 | 174 | 176 |  |
| map_int | 226 | 222 | 503 |  |
| map_str | 428 | 388 | 284 |  |
| matmul | 437 | 221 | 339 | 111 |
| nbody | 298 | 298 | 424 | 284 |
| output | 1052 | 86 | 137 |  |
| particles | 231 | 222 | 358 |  |
| println | 85 | 87 | 1357 |  |
| sieve | 465 | 489 | 468 | 483 |
| sorting | 237 | 223 | 593 |  |
| spectral | 189 | 189 | 220 | 192 |
| strings | 335 | 271 | 377 |  |
| trees | 1873 | 1690 | 1359 | 1721 |

The geometric mean is 1.60 times the speed of Go. Without `println` it is 1.36:
Go's `fmt.Println` does not buffer and QED's `println` does, so that row compares
defaults. `output` buffers on both sides.

QED is slower in these places:

- `map_str`: a QED map owns a copy of each key and reads it on every lookup. Go
  shares the text with the caller and stops at equal pointers.
- `trees`: the time goes to malloc and free, as in C. Go's allocator is faster.
- `sieve`: 4% behind, less than the spread between runs.
- Build time of programs that use much of std: `json` takes 580 ms and Go 152 ms.
  Most of it is the C compiler at -O3.
