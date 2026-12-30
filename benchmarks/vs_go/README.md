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
- Build time of programs that use much of std: `json` takes 585 ms and Go 158 ms.
  Most of it is the C compiler at -O3.
