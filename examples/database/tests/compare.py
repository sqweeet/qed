#!/usr/bin/env python3
"""Runs random SQL in qedb and in sqlite3 and compares every answer.

    python3 tests/compare.py QEDB [--seed N] [--rounds N] [--statements N]
"""
import argparse
import os
import random
import re
import sqlite3
import subprocess
import tempfile

TEXTS = ["", "a", "b", "B", "abc", "it''s", "x_y", "50%", "zebra", "a" * 90, "été"]
COLUMNS = {"i": "INTEGER", "n": "INTEGER", "r": "REAL", "s": "TEXT"}


class Generator:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.in_transaction = False
        self.indexes = []

    def literal(self, kind):
        r = self.r
        if r.random() < 0.08:
            return "NULL"
        if kind == "TEXT":
            return f"'{r.choice(TEXTS)}'"
        if kind == "REAL":
            return str(r.randrange(-40, 40) / 4)
        return str(r.choice([r.randrange(-5, 30), r.randrange(-5, 30), r.randrange(-1000, 1000)]))

    def column(self, kind, alias):
        names = [c for c, k in COLUMNS.items() if k == kind]
        return f"{alias}{self.r.choice(names)}"

    def value(self, kind, alias, depth=2):
        r = self.r
        pick = r.random()
        if depth == 0 or pick < 0.35:
            return self.literal(kind) if r.random() < 0.4 else self.column(kind, alias)
        if kind == "TEXT":
            if pick < 0.6:
                return f"({self.value(kind, alias, depth - 1)} || {self.value(kind, alias, depth - 1)})"
            if pick < 0.8:
                return f"{r.choice(['upper', 'lower'])}({self.value(kind, alias, depth - 1)})"
            return f"coalesce({self.value(kind, alias, depth - 1)}, {self.literal(kind)})"
        if pick < 0.45:
            return f"CASE WHEN {self.condition(alias, depth - 1)} THEN {self.value(kind, alias, depth - 1)} ELSE {self.literal(kind)} END"
        if pick < 0.55:
            return f"abs({self.value(kind, alias, depth - 1)})"
        if kind == "INTEGER" and pick < 0.65:
            return f"length({self.value('TEXT', alias, depth - 1)})"
        ops = "+-*/%" if kind == "INTEGER" else "+-*/"
        return f"({self.value(kind, alias, depth - 1)} {r.choice(ops)} {self.value(kind, alias, depth - 1)})"

    def condition(self, alias, depth=2):
        r = self.r
        pick = r.random()
        if depth > 0 and pick < 0.35:
            return f"({self.condition(alias, depth - 1)} {r.choice(['AND', 'OR'])} {self.condition(alias, depth - 1)})"
        if depth > 0 and pick < 0.42:
            return f"NOT ({self.condition(alias, depth - 1)})"
        kind = r.choice(["INTEGER", "INTEGER", "REAL", "TEXT"])
        left = self.column(kind, alias) if r.random() < 0.7 else self.value(kind, alias, 1)
        if pick < 0.55:
            return f"{left} IS {r.choice(['', 'NOT '])}NULL"
        if pick < 0.65:
            return f"{left} {r.choice(['', 'NOT '])}IN ({', '.join(self.literal(kind) for _ in range(r.randrange(1, 4)))})"
        if pick < 0.72:
            return f"{left} BETWEEN {self.literal(kind)} AND {self.literal(kind)}"
        if pick < 0.78:
            pattern = r.choice(["a%", "%b%", "_", "%", "x_y", "A__"])
            return f"{self.column('TEXT', alias)} {r.choice(['', 'NOT '])}LIKE '{pattern}'"
        if kind == "INTEGER" and r.random() < 0.2:
            kind = "REAL"
        return f"{left} {r.choice(['=', '=', '<', '<=', '>', '>=', '<>'])} {self.literal(kind)}"

    def where(self, alias=""):
        return f" WHERE {self.condition(alias)}" if self.r.random() < 0.85 else ""

    def select(self):
        r = self.r
        pick = r.random()
        if pick < 0.3:
            kinds = [r.choice(["INTEGER", "REAL", "TEXT"]) for _ in range(r.randrange(1, 4))]
            values = ", ".join(self.value(k, "") for k in kinds)
            distinct = r.choice(["", "DISTINCT "])
            return f"SELECT {distinct}{values} FROM {self.table()}{self.where()}"
        if pick < 0.45:
            table = self.table()
            limit = f" LIMIT {r.randrange(12)}" + (f" OFFSET {r.randrange(6)}" if r.random() < 0.5 else "")
            by = f"{r.choice('nrs')} {r.choice(['', 'DESC'])}"
            return f"SELECT * FROM {table}{self.where()} ORDER BY {by}, i {r.choice(['', 'DESC'])}{limit}"
        if pick < 0.7:
            join = r.choice(["JOIN", "JOIN", "LEFT JOIN"])
            column = r.choice(["i", "n", "s"])
            other = "i" if column == "n" and r.random() < 0.5 else column
            on = f"a.{column} = b.{other}"
            if r.random() < 0.3:
                on += f" AND {self.condition('b.', 1)}"
            if r.random() < 0.1:
                on = "a.n < b.n AND a.r > b.r"
            return f"SELECT a.i, b.i, b.s, a.r FROM {self.table()} a {join} {self.table()} b ON {on}{self.where(r.choice(['a.', 'b.']))}"
        if pick < 0.9:
            key = r.choice(["n", "s", "n % 5", "length(s)", "r"])
            having = r.choice(["", f" HAVING count(*) > {r.randrange(4)}"])
            return (f"SELECT {key}, count(*), count(r), sum(n), min(s), max(r), avg(n), count(DISTINCT s) "
                    f"FROM {self.table()}{self.where()} GROUP BY {key}{having}")
        return f"SELECT count(*), sum(r), min(n), max(s), avg(r), sum(n) FROM {self.table()}{self.where()}"

    def table(self):
        return self.r.choice(["t", "u"])

    def row(self):
        r = self.r
        key = "NULL" if r.random() < 0.6 else str(r.randrange(1, 400))
        return f"({key}, {self.literal('INTEGER')}, {self.literal('REAL')}, {self.literal('TEXT')})"

    def statement(self):
        r = self.r
        pick = r.random()
        if pick < 0.45:
            return self.select()
        if pick < 0.65:
            return f"INSERT INTO {self.table()} VALUES {', '.join(self.row() for _ in range(r.choice([1, 1, 3, 20])))}"
        if pick < 0.67:
            return f"INSERT INTO {self.table()} (n, r, s) SELECT n + 1, r, s FROM {self.table()} WHERE i < {r.randrange(40)}"
        if pick < 0.78:
            kind = r.choice(["n", "r", "s"])
            change = f"{kind} = {self.value(COLUMNS[kind], '')}"
            if kind == "s":
                # The key of an index has a limit.
                change = f"s = substr({self.value('TEXT', '')}, 1, 90)"
            if r.random() < 0.1:
                change = f"i = i + {r.choice([1, 1000])}"
            return f"UPDATE {self.table()} SET {change}{self.where()}"
        if pick < 0.85:
            return f"DELETE FROM {self.table()} WHERE {self.condition('')} AND i % 3 = {r.randrange(3)}"
        if pick < 0.88:
            name = f"x{r.randrange(8)}"
            columns = r.choice(["n", "s", "r", "n, s", "s, r", "r, n", "s, n, r"])
            return f"CREATE {r.choice(['', '', '', 'UNIQUE '])}INDEX {name} ON {self.table()} ({columns})"
        if pick < 0.90:
            return f"DROP INDEX x{r.randrange(8)}"
        if pick < 0.905:
            return "DELETE FROM u"
        if self.in_transaction:
            self.in_transaction = r.random() < 0.4
            return r.choice(["COMMIT", "ROLLBACK"]) if not self.in_transaction else self.select()
        self.in_transaction = r.random() < 0.5
        return "BEGIN" if self.in_transaction else self.select()


def shown(value):
    if value is None:
        return "NULL"
    return repr(value) if isinstance(value, float) else str(value)


def expected(statements):
    db = sqlite3.connect(":memory:", isolation_level=None)
    out = []
    for s in statements:
        try:
            out.append(["|".join(map(shown, row)) for row in db.execute(s)])
        except sqlite3.Error as e:
            out.append(f"error: {e}")
    return out


def actual(program, path, statements):
    text = "".join(f"{s};\nSELECT '#mark';\n" for s in statements) + ".check\n"
    run = subprocess.run([program, "--cache", "40", "--fast", path], input=text, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    parts = run.stdout.split("#mark\n")
    out = [p.split("\n")[:-1] for p in parts]
    return [p[0] if p and p[0].startswith("error:") else p for p in out], run.returncode


def cells_equal(a, b):
    if a == b:
        return True
    try:
        x, y = float(a), float(b)
    except ValueError:
        return False
    return "." in a and "." in b and abs(x - y) <= 1e-9 * max(abs(x), abs(y))


def normal(row):
    """One way to write a number: sqlite3 stores -0.0 as the integer 0."""
    number = lambda cell: repr(float(cell) + 0.0) if re.fullmatch(r"-?[0-9.]+(e[+-]?\d+)?", cell) and "." in cell else cell
    return "|".join(map(number, row.split("|")))


def same(s, mine, theirs):
    if isinstance(mine, str) or isinstance(theirs, str):
        return isinstance(mine, str) and isinstance(theirs, str)
    mine, theirs = [normal(x) for x in mine], [normal(x) for x in theirs]
    if "ORDER BY" not in s:
        mine, theirs = sorted(mine), sorted(theirs)
    return len(mine) == len(theirs) and all(
        len(a.split("|")) == len(b.split("|")) and all(map(cells_equal, a.split("|"), b.split("|")))
        for a, b in zip(mine, theirs))


def main():
    options = argparse.ArgumentParser()
    options.add_argument("program")
    options.add_argument("--seed", type=int, default=1)
    options.add_argument("--rounds", type=int, default=20)
    options.add_argument("--statements", type=int, default=400)
    options = options.parse_args()
    errors = rows = cut = 0
    for seed in range(options.seed, options.seed + options.rounds):
        make = Generator(seed)
        create = "(i INTEGER PRIMARY KEY, n INTEGER, r REAL, s TEXT)"
        statements = [f"CREATE TABLE t {create}", f"CREATE TABLE u {create}"]
        statements += [make.statement() for _ in range(options.statements)]
        statements += ["SELECT * FROM t ORDER BY i", "SELECT * FROM u ORDER BY i"]
        want = expected(statements)
        with tempfile.TemporaryDirectory() as folder:
            got, status = actual(options.program, os.path.join(folder, "db"), statements)
        for number, (s, mine, theirs) in enumerate(zip(statements, got, want)):
            if s.startswith("UPDATE") and "UNIQUE" in str(mine) + str(theirs) and isinstance(mine, str) != isinstance(theirs, str):
                # Whether two rows meet for a moment depends on the order of the rows, which is free.
                cut += 1
                break
            if not same(s, mine, theirs):
                if isinstance(mine, list) and isinstance(theirs, list):
                    mine, theirs = [x for x in mine if x not in theirs] or mine, [x for x in theirs if x not in mine] or theirs
                raise SystemExit(f"seed {seed}, statement {number}:\n{s}\nqedb:   {str(mine)[:600]}\nsqlite: {str(theirs)[:600]}")
            errors += isinstance(mine, str)
            rows += 0 if isinstance(mine, str) else len(mine)
        if len(got) != len(want) + 1 or not got[-1][0].startswith("ok"):
            raise SystemExit(f"seed {seed}: the program stopped early or .check failed: {status} {got[-1]}")
    print(f"{options.rounds} rounds, {rows} rows and {errors} errors agree with sqlite3, {cut} rounds ended early")


if __name__ == "__main__":
    main()
