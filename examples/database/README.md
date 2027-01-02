# qedb

An embedded SQL database in a single file, with a command-line shell. About 5,000 lines of QED, no libraries besides libc.

```sh
cd examples/database
qedc build -o qedb
./qedb shop.db "CREATE TABLE item (id INTEGER PRIMARY KEY, name TEXT, price REAL);"
./qedb shop.db "INSERT INTO item VALUES (1, 'pen', 1.5), (2, 'ink', 4.0);"
./qedb shop.db "SELECT name FROM item WHERE price > 2 ORDER BY name;"
./qedb shop.db                   # reads statements from the terminal or a pipe
```

`qedb [--cache PAGES] [--fast] FILE [SQL]`. The shell also knows `.tables`, `.schema`, `.stats`, `.check` (checks the whole file) and `.quit`. Errors go to stderr, and the exit code is 1 if any statement failed.

## What it can do

- `CREATE TABLE` and `DROP TABLE` with `PRIMARY KEY`, `UNIQUE`, `NOT NULL`, `CREATE INDEX`, `DROP INDEX`
- `INSERT`, `UPDATE`, `DELETE`, `BEGIN`, `COMMIT`, `ROLLBACK`
- `SELECT` with `WHERE`, `JOIN`, `LEFT JOIN`, `GROUP BY`, `HAVING`, `ORDER BY`, `LIMIT`, `DISTINCT` and aggregates
- Types `INTEGER`, `REAL`, `TEXT` and `NULL`

## How it works

| Layer | Files in `src` |
| --- | --- |
| Shell | `main` |
| SQL text | `lexer`, `parser`, `expressions`, `ast` |
| Planning | `binder` finds names, `plan` picks indexes |
| Execution | `scan`, `aggregate`, `select`, `change`, `evaluate`, `functions` |
| Tables | `catalog`, `record`, `value`, `journal`, `database` |
| Storage | `btree`, `cursor`, `node` on top of `pager`, `wal`, `file`, `binary` |

Tables and indexes are B-trees of fixed-size pages. The page cache holds a limited number of them. Changed pages go to a write-ahead log (`FILE-wal`) with a checksum in every frame. A commit is a marked frame, so after a crash the log is replayed up to the last commit and the rest is ignored.

## Tests

```sh
qedc test src/wal.qed -lm             # QED tests of one module
qedc test tests/btree_test.qed -lm
python3 tests/compare.py ./qedb       # random SQL, every answer compared with sqlite3
python3 tests/crash.py ./qedb         # SIGKILL while it writes, then recovery
python3 tests/crash.py ./qedb --damage   # the end of the log is also damaged
```

`cargo test the_database` in the repository root builds the shell and runs short versions of the scripts.

A script of 47 MB that inserts 1.2 million rows with two indexes in one transaction took 13.0 seconds on Linux x86_64 with a page cache of 8 MB, and 8.3 seconds with 80 MB. sqlite3 needed 14.0 and 8.7 seconds for the same text and the same cache sizes. With prepared statements, which qedb does not have, sqlite3 needs 8.0 and 4.4 seconds. The file of qedb is twice as large (167 MB against 79 MB), mainly because its keys and cell headers hold numbers of a fixed size.

## Limits

- No subqueries. Joins run in the order they are written.
- Column types are strict: text does not go into an `INTEGER` column.
- An index key has at most 900 bytes.
- One process at a time, on POSIX systems only.
- After an I/O error or a damaged page the open transaction is over.
- A column outside `GROUP BY` and aggregates shows its value from the first row of the group.
- `UPDATE` checks `UNIQUE` row by row, so shifting neighbouring keys may fail depending on the order.
- `--fast` does not wait for the disk. A power failure can then lose data.
