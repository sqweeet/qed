#!/usr/bin/env python3
"""Runs random programs in Rill and in Python and compares what they print.

usage: compare.py path/to/rill [--seed N] [--cases N]

The Python side is a separate evaluator: every program is written twice, once
in each language, from the same random tree. Numbers wrap at 64 bits.
"""
import argparse
import random
import subprocess
import sys
import tempfile

PRELUDE = '''
import sys
sys.setrecursionlimit(100000)
class Stop(Exception): pass
def w(n): return (n + 2**63) % 2**64 - 2**63
def div(a, b):
    if b == 0: raise Stop("division by zero")
    q = abs(a) // abs(b)
    return w(q if (a < 0) == (b < 0) else -q)
def mod(a, b):
    if b == 0: raise Stop("division by zero")
    return w(a - b * (abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)))
def at(l, i):
    if i < -len(l) or i >= len(l): raise Stop("index")
    return l[i]
def put(l, i, v):
    if i < -len(l) or i >= len(l): raise Stop("index")
    l[i] = v
def show(v):
    if v is None: return "nil"
    if v is True: return "true"
    if v is False: return "false"
    if isinstance(v, list): return "[" + ", ".join(map(quoted, v)) + "]"
    if isinstance(v, dict): return "{" + ", ".join(quoted(k) + ": " + quoted(x) for k, x in v.items()) + "}"
    return str(v)
def quoted(v): return '"' + v + '"' if isinstance(v, str) else show(v)
def out(*a): print(*map(show, a))
'''


class Program:
    """Writes one program in both languages, statement by statement."""

    def __init__(self, seed):
        self.r = random.Random(seed)
        self.rill, self.py = [], []
        self.depth, self.count, self.budget = 0, 0, 60
        self.functions = []  # (name, number of parameters)

    def line(self, rill, py):
        self.rill.append("    " * self.depth + rill)
        if py:
            self.py.append("    " * self.depth + py)

    def name(self):
        self.count += 1
        return f"v{self.count}"

    def pick(self, scope, kind):
        names = [n for n, k, _ in scope if k == kind]
        return self.r.choice(names) if names else None

    def integer(self, scope, deep=3):
        r = self.r
        kind = r.randrange(12) if deep else r.randrange(2)
        name = self.pick(scope, "int")
        if kind == 0 or (kind == 1 and not name):
            n = r.choice([0, 1, 2, 3, 7, 10, 63, 100, 2**31, 2**62, r.randrange(1000)])
            return (str(n),) * 2
        if kind == 1:
            return (name,) * 2
        a, b = self.integer(scope, deep - 1), self.integer(scope, deep - 1)
        if kind <= 4:
            op = r.choice("+-*&|^")
            return f"({a[0]} {op} {b[0]})", f"w({a[1]} {op} {b[1]})"
        if kind in (5, 6) and r.random() < 0.97:
            # Most programs should not end with a division by zero.
            b = f"({b[0]} | 1)", f"({b[1]} | 1)"
        if kind == 5:
            return f"({a[0]} / {b[0]})", f"div({a[1]}, {b[1]})"
        if kind == 6:
            return f"({a[0]} % {b[0]})", f"mod({a[1]}, {b[1]})"
        if kind == 7:
            op = r.choice(["<<", ">>"])
            return f"({a[0]} {op} {b[0]})", f"w({a[1]} {op} ({b[1]} & 63))"
        if kind == 8:
            c = self.condition(scope, deep - 1)
            return f"(if {c[0]} {{ {a[0]} }} else {{ {b[0]} }})", f"({a[1]} if {c[1]} else {b[1]})"
        items = self.pick(scope, "list")
        if kind == 9 and items and r.random() < 0.3:
            return f"{items}[{a[0]} % 5]", f"at({items}, mod({a[1]}, 5))"
        if kind == 10 and items:
            return f"{items}.len()", f"len({items})"
        if self.functions:
            f, n = r.choice(self.functions)
            args = [self.integer(scope, 0) for _ in range(n)]
            return f"{f}(" + ", ".join(x[0] for x in args) + ")", f"{f}(" + ", ".join(x[1] for x in args) + ")"
        return f"(-{a[0]})", f"w(-{a[1]})"

    def condition(self, scope, deep=2):
        r = self.r
        if deep and r.random() < 0.3:
            a, b = self.condition(scope, deep - 1), self.condition(scope, deep - 1)
            op = r.choice(["and", "or"])
            return f"({a[0]} {op} {b[0]})", f"({a[1]} {op} {b[1]})"
        if deep and r.random() < 0.15:
            a = self.condition(scope, deep - 1)
            return f"(not {a[0]})", f"(not {a[1]})"
        a, b = self.integer(scope, deep), self.integer(scope, deep)
        op = r.choice(["<", "<=", ">", ">=", "==", "!="])
        return f"({a[0]} {op} {b[0]})", f"({a[1]} {op} {b[1]})"

    def body(self, scope, loop, function):
        self.depth += 1
        inner = list(scope)
        for _ in range(self.r.randrange(1, 5)):
            self.statement(inner, loop, function)
        self.line("", "pass")
        self.depth -= 1

    def statement(self, scope, loop, function):
        r = self.r
        self.budget -= 1
        kind = r.randrange(16) if self.budget > 0 else r.randrange(5)
        e = self.integer(scope)
        name = self.pick([v for v in scope if v[2]], "int")
        if kind <= 1:
            v = self.name()
            self.line(f"let {v} = {e[0]};", f"{v} = {e[1]}")
            scope.append((v, "int", True))
        elif kind == 2 and name:
            self.line(f"{name} = {e[0]};", f"{name} = {e[1]}")
        elif kind == 3 and name:
            op = r.choice("+-*")
            self.line(f"{name} {op}= {e[0]};", f"{name} = w({name} {op} {e[1]})")
        elif kind == 4:
            shown = [n for n, _, _ in r.sample(scope, min(3, len(scope)))]
            self.line(f"println({', '.join([e[0]] + shown)});", f"out({', '.join([e[1]] + shown)})")
        elif kind == 5:
            v, items = self.name(), [self.integer(scope, 1) for _ in range(r.randrange(5))]
            self.line(f"let {v} = [{', '.join(i[0] for i in items)}];", f"{v} = [{', '.join(i[1] for i in items)}]")
            scope.append((v, "list", True))
        elif kind == 6 and self.pick(scope, "list"):
            items = self.pick(scope, "list")
            if r.random() < 0.5:
                self.line(f"if {items}.len() < 50 {{ {items}.push({e[0]}); }}", f"if len({items}) < 50: {items}.append({e[1]})")
            else:
                self.line(f"{items}[0] = {e[0]};", f"put({items}, 0, {e[1]})")
        elif kind in (7, 8):
            c = self.condition(scope)
            self.line(f"if {c[0]} {{", f"if {c[1]}:")
            self.body(scope, loop, function)
            if r.random() < 0.5:
                self.line("} else {", "")
                self.py.append("    " * self.depth + "else:")
                self.body(scope, loop, function)
            self.line("}", "")
        elif kind in (9, 10) and loop < 2:
            v, n = self.name(), r.randrange(6)
            self.line(f"for {v} in 0..{n} {{", f"for {v} in range(0, {n}):")
            self.body(scope + [(v, "int", False)], loop + 1, function)
            self.line("}", "")
        elif kind == 11 and self.pick(scope, "list") and loop < 2:
            v, items = self.name(), self.pick(scope, "list")
            self.line(f"for {v} in {items}.slice(0, 4) {{", f"for {v} in {items}[0:4]:")
            self.body(scope + [(v, "int", False)], loop + 1, function)
            self.line("}", "")
        elif kind == 12 and loop:
            c, word = self.condition(scope, 1), r.choice(["break", "continue"])
            self.line(f"if {c[0]} {{ {word}; }}", f"if {c[1]}: {word}")
        elif kind == 13 and function:
            c = self.condition(scope, 1)
            self.line(f"if {c[0]} {{ return {e[0]}; }}", f"if {c[1]}: return {e[1]}")
        elif kind == 14:
            # A closure that changes a variable outside of it, as a cell.
            v, f = self.name(), self.name()
            self.line(f"let {v} = [{e[0]}];", f"{v} = [{e[1]}]")
            self.line(f"let {f} = fn(x) {{ {v}[0] += x; return {v}[0] * 2; }};",
                      f"{f} = lambda x, c={v}: (c.__setitem__(0, w(c[0] + x)), w(c[0] * 2))[1]")
            a = self.integer(scope, 1)
            self.line(f"println({f}({a[0]}), {v});", f"out({f}({a[1]}), {v})")
        else:
            v, a, b = self.name(), self.integer(scope, 1), self.integer(scope, 1)
            self.line(f'let {v} = {{ "a": {a[0]}, "b": {b[0]} }};', f'{v} = {{"a": {a[1]}, "b": {b[1]}}}')
            self.line(f'{v}["c"] = {v}["a"]; {v}.remove("b"); println({v}, {v}.len());',
                      f'{v}["c"] = {v}["a"]; {v}.pop("b"); out({v}, len({v}))')

    def write(self):
        for _ in range(self.r.randrange(4)):
            name, n = f"f{len(self.functions)}", self.r.randrange(4)
            params = [self.name() for _ in range(n)]
            self.line(f"fn {name}({', '.join(params)}) {{", f"def {name}({', '.join(params)}):")
            self.body([(p, "int", True) for p in params], 0, True)
            self.line("    return 1;", "    return 1")
            self.line("}", "")
            self.functions.append((name, n))
            self.budget = 60
        scope = []
        for _ in range(12):
            self.statement(scope, 0, False)
        return "\n".join(self.rill) + "\n", "\n".join(self.py) + "\n"


def expected(code):
    lines = []
    env = {}
    exec(PRELUDE, env)
    env["print"] = lambda *a: lines.append(" ".join(a))
    try:
        exec(compile(code, "program", "exec"), env)
        return lines, None
    except env["Stop"] as stop:
        return lines, str(stop)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("rill")
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--cases", type=int, default=200)
    a = p.parse_args()
    failed = 0
    with tempfile.TemporaryDirectory() as folder:
        for seed in range(a.seed, a.seed + a.cases):
            rill, py = Program(seed).write()
            want, stop = expected(py)
            path = f"{folder}/{seed}.rill"
            with open(path, "w") as f:
                f.write(rill)
            run = subprocess.run([a.rill, path], capture_output=True, text=True, timeout=60)
            have = run.stdout.splitlines()
            mistake = next((i for i, line in enumerate(have) if line.startswith("error: ")), None)
            message = have[mistake] if mistake is not None else ""
            ok = have[:mistake] == want and (stop is not None) == (mistake is not None) and (stop or "") in message
            if not ok or run.returncode != (1 if stop else 0):
                failed += 1
                with open(f"/tmp/rill-{seed}.rill", "w") as f:
                    f.write(rill)
                print(f"seed {seed} differs (/tmp/rill-{seed}.rill): Python stopped with {stop}, Rill with {message!r}")
    print(f"{a.cases} programs, {failed} differ")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
