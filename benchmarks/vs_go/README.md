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
| fannkuch | 182 | 182 | 206 | 189 |
| json | 292 | 291 | 668 |  |
| lines | 174 | 171 | 190 |  |
| map_int | 240 | 242 | 593 |  |
| map_str | 522 | 548 | 360 |  |
| matmul | 440 | 222 | 344 | 116 |
| nbody | 299 | 300 | 405 | 288 |
| output | 1059 | 90 | 139 |  |
| particles | 235 | 231 | 364 |  |
| println | 86 | 86 | 1400 |  |
| sieve | 494 | 496 | 476 | 488 |
| sorting | 239 | 237 | 589 |  |
| spectral | 190 | 190 | 221 | 191 |
| strings | 286 | 265 | 385 |  |
| trees | 1876 | 1710 | 1424 | 1719 |

The geometric mean is 1.61 times the speed of Go. Without `println` it is 1.37:
Go's `fmt.Println` does not buffer and QED's `println` does, so that row compares
defaults. `output` buffers on both sides.

QED is slower in these places:

- `map_str`: a QED map owns a copy of each key and reads it on every lookup. Go
  shares the text with the caller and stops at equal pointers.
- `trees`: the time goes to malloc and free, as in C. Go's allocator is faster.
- `sieve`: 4% behind, less than the spread between runs.
- Build time of programs that use much of std: `json` takes 580 ms and Go 152 ms.
  Most of it is the C compiler at -O3.
