# gzip

Packs and unpacks real `.gz` files in both directions with the system `gzip`.

```sh
qedc build examples/gzip/main.qed -o qgzip
./qgzip -9 notes.txt notes.txt.gz
./qgzip -d notes.txt.gz copy.txt        # - is standard input or output
qedc test examples/gzip/format.qed
python3 examples/gzip/check.py ./qgzip 5    # exchange files with gzip, 5 MB each
```

| File | Contents |
| --- | --- |
| `checksum.qed` | CRC-32, eight bytes at a time, and Adler-32. Passes `--strict`. |
| `huffman.qed` | Canonical codes with a length limit |
| `deflate.qed` | LZ77 with hash chains and lazy matching ([RFC 1951](https://www.rfc-editor.org/rfc/rfc1951)) |
| `inflate.qed` | The decoder |
| `format.qed` | gzip files ([RFC 1952](https://www.rfc-editor.org/rfc/rfc1952)) and zlib streams |

Files are held in memory as a whole. Damaged files end with an error.
