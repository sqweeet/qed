# Word indexer

Reads all files below a folder with several threads, and shows in which files a word is and how often.

```sh
qedc run examples/indexer/main.qed -- examples 0 thread the
qedc test examples/indexer/index.qed
```

The arguments are the folder, the number of threads (0 for all processors) and the words. Upper and lower case ASCII letters are the same. Files with a zero byte and names that start with a dot are left out. The time goes to stderr; the rest is the same for every number of threads and on every backend.

| File | Contents |
| --- | --- |
| `index.qed` | The threads and the index |
| `main.qed` | The list of files and the output |

How the work is shared:

1. Every reader takes the number of the next file from a `*AtomicInt` and counts its words in maps of its own, one for each of 32 groups of words.
2. When no file is left, it sends every group through the `*Channel` of that group. The maps move, nothing is copied.
3. `parallel_map` puts the parts of each group together. Two threads never have the same map, so there is no lock.

Time for 320 files with 25.6 million words (183 MB, already in the memory of the system), the middle one of 7 runs on a virtual machine with 4 processors (Intel Xeon, 2.9 GHz, Linux):

| Threads | Time | Speed-up |
| ---: | ---: | ---: |
| 1 | 4.71 s | 1.0 |
| 2 | 2.46 s | 1.9 |
| 3 | 1.59 s | 3.0 |
| 4 | 1.30 s | 3.6 |

The whole index stays in memory.
