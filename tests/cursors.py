#!/usr/bin/env python3
"""Random programs that walk owned lists and trees. Requires macOS or Linux, cc and a built qedc.

    cargo build --release
    python3 tests/cursors.py --cases 600 --seed 1

Borrowed pointers walk through chains of `own` fields while the program cuts,
moves and replaces parts of them: before the pointer, at it and below it, also
in loops, on branches and in functions. Copies of a struct by value share its
parts, so they end with these. A pointer must stay usable only if what
was freed lies below it (src/memory/above.rs). A rejected line is removed and
the rest is tried again. What is accepted runs under tests/ownership_guard.c
with and without overwriting freed memory, must print the same text both times,
and must free everything exactly once. The second kind of program stores a
pointer to an object before the object gets its owner.

In half of the programs the nodes have a plain pointer `up` as well. Such a
pointer may lead to what was freed, so a variable ends there if the program cuts
something more than one step below it.
"""
import argparse
import collections
import concurrent.futures
from pathlib import Path
import random
import re
import subprocess
import tempfile

from ownership import MODES, PRELOAD, ROOT, build_guard, run

PRELUDE = '''import std.vec { Vec, new_vec };
struct N { v: int; own s: str; own a: *N; own b: *N; up: *N; own kids: *Vec<*N>; }
struct L { own a: *N; own b: *N; at: *N; note: str; }
struct W { at: *L; }
struct V { v: int; own s: str; own a: *N; }
fn mk(v: int, deep: int) -> *N {
    if deep == 0 { return null; }
    let n = new N { v: v, s: f"s{v}", a: mk(v * 2, deep - 1), b: mk(v * 2 + 1, deep - 1), up: null, kids: new_vec<*N>() };
    if deep > 1 { n.kids.push(mk(v + 50, 1)); if deep > 2 { n.kids.push(mk(v + 60, deep - 2)); } }
    return n;
}
fn show(n: *N) { if n == null { println("null"); return; } println(n.v, n.s); }
fn show_copy(c: V) { println(c.v, c.s); show(c.a); }
fn cut(n: *N) { if n != null { n.a = null; } }
fn trim(n: *N) { if n != null { n.kids.clear(); } }
fn skip(n: *N) { if n != null && n.a != null { n.a = move n.a.b; } }
fn hang(n: *N, own m: *N) { if n != null { n.b = m; } }
fn last(n: *N) -> *N { let c = n; while c != null && c.a != null { c = c.a; } return c; }
fn left(n: *N) -> *N { if n == null { return null; } return n.a; }
fn either(n: *N, m: *N) -> *N { if n == null { return m; } return n; }
fn rename(n: *N) { if n != null { n.s = f"r{n.v}"; } }
fn drop_first(l: *L) { if l.a != null { l.a = move l.a.a; } }
fn walk(h: *N, k: int) {
    let prev: *N = null; let cur = h;
    while cur != null { if cur.v % k == 0 && prev != null { prev.a = move cur.a; cur = prev.a; } else { prev = cur; cur = cur.a; } }
    show(prev);
}
'''
FOLLOWER = 'if cur.v % k == 0 && prev != null { prev.a = move cur.a; cur = prev.a; } else { prev = cur; cur = cur.a; }'
SINGLE = 'prev = cur; if cur.a != null && cur.a.v % k == 0 { let gone = move cur.a; cur.a = move gone.a; } cur = cur.a;'
assert FOLLOWER in PRELUDE
FIRST = PRELUDE.count('\n') + 1
END = 'reached the end'
NAMES = ['p', 'q', 'r', 's']
COPIES = ['c', 'd']


def shape(source, has_up):
    """Nodes with `up`, or without this field and everything that uses it."""
    if has_up:
        return source.replace(FOLLOWER, SINGLE).replace('show(prev);', 'show(null);')
    source = source.replace(' up: *N;', '').replace(' up: null,', '')
    source = re.sub(r'[\w.]+\.up = [\w.]+;', '', source)
    return re.sub(r'\.up\b', '.a', source)


class Program:
    def __init__(self, rng):
        self.rng, self.loops, self.free = rng, 0, 0
        self.lines = [('let h = mk(1, 5);', True), ('let l = new L { a: mk(3, 4), b: mk(4, 4), at: null, note: "" };', True)]
        self.lines += [(f'let {name}: *N = {rng.choice(["null", "h", "l.a"])};', True) for name in NAMES]
        self.lines.append(('let w = V { v: 5, s: f"w{h.v}", a: mk(5, 4) };', True))
        self.lines += [(f'let {name} = w;', True) for name in COPIES]
        self.block(rng.randint(5, 12), 0)
        self.lines += [(f'show_copy({name});', False) for name in COPIES]
        self.lines += [(f'show({name});', False) for name in NAMES]

    def add(self, text, fixed=False):
        self.lines.append((text, fixed))

    def block(self, count, depth):
        for _ in range(count):
            if depth < 2 and self.rng.random() < 0.2:
                self.nested(depth)
            else:
                self.add(self.statement())

    def nested(self, depth):
        if self.rng.random() < 0.6:
            name = f'i{self.loops}'
            self.loops += 1
            self.add(f'let {name} = 0;', True)
            self.add(f'while {name} < {self.rng.randint(2, 4)} {{', True)
            self.add(f'{name} += 1;', True)
            self.block(self.rng.randint(2, 6), depth + 1)
        else:
            self.add(f'if {self.pick()} != null {{', True)
            self.block(self.rng.randint(1, 4), depth + 1)
            if self.rng.random() < 0.5:
                self.add('} else {', True)
                self.block(self.rng.randint(1, 4), depth + 1)
        self.add('}', True)

    def pick(self):
        return self.rng.choice(NAMES)

    def field(self):
        return self.rng.choice('aab')

    def top(self):
        return self.rng.choice(['h', 'l.a', 'l.b'])

    def guarded(self, name, text, *fields):
        """The statement if the pointers on the way are not null."""
        tests, place = [f'{name} != null'], name
        for field in fields:
            place += f'.{field}'
            tests.append(f'{place} != null')
        return f'if {" && ".join(tests)} {{ {text} }}'

    def statement(self):
        rng, x, y, f, g = self.rng, self.pick(), self.pick(), self.field(), self.field()
        self.free += 1
        t = f't{self.free}'
        steps = [
            (5, lambda: f'{x} = {y};'),
            (7, lambda: self.guarded(y, f'{x} = {y}.{f};')),
            (3, lambda: self.guarded(y, f'{x} = {y}.{f}.{g};', f)),
            (2, lambda: f'{x} = {self.top()};'),
            (1, lambda: f'{x} = null;'),
            (2, lambda: self.guarded(y, f'if {y}.kids.len > 0 {{ {x} = {y}.kids.get(0); }}')),
            (2, lambda: f'{x} = {rng.choice(["last", "left"])}({y});'),
            (1, lambda: f'{x} = either({y}, {self.pick()});'),
            (4, lambda: self.guarded(x, f'{x}.{f} = move {x}.{f}.{g};', f)),
            (4, lambda: self.guarded(x, f'if {y} != null {{ {x}.{f} = move {y}.{g}; }}')),
            (3, lambda: self.guarded(x, f'{x}.{f} = null;')),
            (2, lambda: self.guarded(x, f'{x}.{f} = new N {{ v: 9, s: "new", a: move {x}.{f}, b: null, up: null, kids: new_vec<*N>() }};')),
            (2, lambda: self.guarded(x, f'let {t} = move {x}.{f}; {x}.{g} = move {t};')),
            (2, lambda: self.guarded(x, f'let {t} = move {x}.{f}; if {y} != null {{ {y}.{g} = move {t}; }}')),
            (1, lambda: self.guarded(x, f'if {x}.{f} != null {{ {x}.{f}.{g} = move {x}; }}')),
            (1, lambda: f'if {self.top()} != null {{ let {t} = move {self.top()}; if {y} != null {{ {y}.{f} = move {t}; }} }}'),
            (1, lambda: f'{self.top()} = mk({self.free}, 3);'),
            (1, lambda: self.guarded(x, f'hang({y}, move {x}.{f});')),
            (3, lambda: f'{rng.choice(["cut", "trim", "skip"])}({x});'),
            (1, lambda: self.guarded(x, f'{rng.choice(["cut", "trim", "skip"])}({x}.{f});')),
            (1, lambda: self.guarded(x, f'{x}.kids.push(mk(7, 2));')),
            (1, lambda: f'walk({x}, {rng.randint(2, 4)});'),
            (1, lambda: 'drop_first(l);'),
            (1, lambda: f'l.at = {x};'),
            (1, lambda: f'{x} = l.at;'),
            (1, lambda: self.guarded(x, f'{x}.s = {x}.s + "+";')),
            (1, lambda: self.guarded(x, f'if {x}.{f} != null {{ {x}.{f}.up = {x}; }}')),
            (1, lambda: self.guarded(x, f'{y} = {x}.up;')),
            (6, lambda: f'show({x});'),
            (1, lambda: f'{rng.choice(COPIES)} = w;'),
            (1, lambda: f'show_copy({rng.choice(COPIES)});'),
            (1, lambda: f'{x} = {rng.choice(["w", *COPIES])}.a;'),
            (1, lambda: rng.choice(['w.s = w.s + "-";', 'w.a = null;', 'if w.a != null { w.a = move w.a.a; }', 'cut(w.a);'])),
        ]
        return rng.choices([make for _, make in steps], [weight for weight, _ in steps])[0]()

    def render(self):
        body = '\n'.join(f'    {line}' for line, _ in self.lines)
        return shape(f'{PRELUDE}fn main() {{\n{body}\n    println("{END}");\n}}\n', self.has_up)


class EarlyProgram(Program):
    """A function stores a pointer to a new object in a plain field before the
    object gets its owner (src/memory/analyzer/follow.rs). Its parameters are
    the same objects in some calls."""

    def __init__(self, rng):
        self.rng, self.loops, self.free = rng, 0, 0
        self.lines = [('let n = mk(9, 2); let m = mk(8, 2);', True), ('let t: *N = null; let o: *N = null;', True)]
        self.block(rng.randint(4, 10), 0)
        self.lines += [('show(t);', False), ('show(o);', False), ('show(l.at);', False), ('show(q.at);', False)]
        self.calls = rng.choice(['early(l, l, null, w);', 'early(l, l, k.a, w);', 'early(l, k, null, w);', 'early(k, l, k.b, w);'])

    def pick(self):
        return self.rng.choice(['l.a', 'q.a', 'l.at', 'n', 'x', 'o'])

    def copy(self, one):
        """`w.at` leads to one of the lists as well. A text or a pointer is
        read out of the new object there, and its place is changed."""
        rng, new = self.rng, self.rng.choice('nnnm')
        read = rng.choice(['w.at.note = w.at.at.s;', 'w.at.note = w.at.at.s;', 'l.note = q.at.s;', f'{one}.note = {new}.s;', 'w.at.note = q.at.s;'])
        end = rng.choice(['{}.s = f"z{{1}}";', '{}.s = f"z{{1}}";', 'rename({});'])
        steps = [(0.9, f'{one}.at = {new};'), (0.9, read), (0.4, end.format(new)), (0.9, f'{one}.a = move {new};'),
                 (0.6, end.format(f'{one}.a')), (0.8, f'println({one}.note);')]
        return f'if {new} != null {{ ' + ' '.join(step for chance, step in steps if rng.random() < chance) + ' }'

    def statement(self):
        rng, one, new = self.rng, self.rng.choice('lq'), self.rng.choice('nnnm')
        steps = [
            (8, f'{one}.at = {new};'),
            (6, f'{one}.{self.field()} = move {new};'),
            (3, f'{one}.at = {new}; {rng.choice("llq")}.{self.field()} = move {new};'),
            (3, f'o = {one}.at; {one}.at = {new}; if o != null {{ o.a = move {new}; }} else {{ {one}.a = move {new}; }}'),
            (3, f'{new}.a = move {one}.a; if {new}.a != null {{ {new}.a.up = {new}; }} else {{ {one}.at = {new}; }} {one}.a = move {new};'),
            (2, f'if x != null {{ x.a = move {new}; }}'),
            (2, f'{one}.at = null;'),
            (1, f'{one}.a = null;'),
            (3, f't = {one}.at;'),
            (2, f'if {one}.at != null {{ t = {one}.at.{rng.choice(["up", "a"])}; }}'),
            (1, f'o = {rng.choice(["n", "m", "x", "t"])};'),
            (2, f'if {new} != null {{ {new}.{rng.choice("ab")} = null; }}'),
            (3, f'if {new} != null {{ {new}.up = {rng.choice(["n", "m", "x", "l.a", "l.at", "null"])}; }}'),
            (2, f'{new} = {rng.choice(["null", "mk(7, 2)"])};'),
            (5, self.copy(one)),
            (1, f'cut({one}.a);'),
            (1, f'if {self.pick()} == null {{ return; }}'),
            (3, f'show({rng.choice(["t", "o", "l.at", "q.at"])});'),
        ]
        return rng.choices([text for _, text in steps], [weight for weight, _ in steps])[0]

    def render(self):
        body = '\n'.join(f'    {line}' for line, _ in self.lines)
        main = 'let l = new L { a: mk(3, 3), b: null, at: null, note: "" }; let k = new L { a: mk(4, 2), b: null, at: null, note: "" }; let w = new W { at: l };'
        ends = f'show(l.at); show(k.at); println(l.note, k.note); println("{END}");'
        return shape(f'{PRELUDE}fn early(l: *L, q: *L, x: *N, w: *W) {{\n{body}\n}}\nfn main() {{ {main} {self.calls} {ends} }}\n', self.has_up)


def accepted(qedc, program, entry, binary, flags, codes):
    """Removes rejected lines until the program compiles."""
    rng = random.Random(1)
    while program.lines:
        source = program.render()
        entry.write_text(source)
        built = run([qedc, 'build', entry, *flags, '-o', binary])
        if built.returncode == 0:
            return source
        text = (built.stdout + built.stderr).decode()
        code, line = re.search(r'error\[(E\d+)\]', text), re.search(r'\.qed:(\d+):', text)
        if 'panicked at' in text or not code or not line:
            raise AssertionError(f'compiler failure\n{text}\n{source}')
        codes[code.group(1)] += 1
        named = [int(line.group(1))] + [int(n) for n in re.findall(r'line (\d+)', text)]
        guilty = [n - FIRST - 1 for n in named]
        guilty = [n for n in guilty if 0 <= n < len(program.lines) and not program.lines[n][1]]
        if not guilty:
            return None
        program.lines.pop(guilty[0] if rng.random() < 0.7 else guilty[-1])
    return None


def check(qedc, guard, folder, seed, codes, kind=Program):
    program = kind(random.Random(seed))
    program.has_up = seed % 2 == 0
    entry, binary = folder / f'c{seed}.qed', folder / f'c{seed}'
    source = accepted(qedc, program, entry, binary, MODES[seed % len(MODES)], codes)
    if source is None:
        return 'dropped'
    keep = run([binary], **{PRELOAD: str(guard)}, GUARD_KEEP='1')
    wipe = run([binary], **{PRELOAD: str(guard)})
    counts = re.search(rb'guard leaked=(-?\d+) double=(\d+) foreign=(\d+)', wipe.stderr)
    fault = re.search(rb'guard fault=(\d+)', wipe.stderr)
    ended = END.encode() in wipe.stdout
    same = (keep.stdout, keep.returncode) == (wipe.stdout, wipe.returncode)
    bad_frees = counts and counts.group(2, 3) != (b'0', b'0')
    # A local that moved into a plain field has no owner, so nobody frees it.
    leaked = kind is Program and counts and ended and counts.group(1) != b'0'
    crashed = int(fault.group(1)) >= 4096 if fault else not counts
    if not same or bad_frees or leaked or crashed:
        raise AssertionError(f'seed {seed}: same output {same}, {wipe.stderr[-200:]!r}, status {wipe.returncode}\n{source}')
    entry.unlink()
    binary.unlink()
    return 'null pointer' if fault else 'clean' if ended else 'stopped by a check'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target/release/qedc')
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--cases', type=int, default=200, help='programs of each kind')
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    codes, results, failed = collections.Counter(), collections.Counter(), []
    with tempfile.TemporaryDirectory(dir=ROOT / 'target') as temp:
        folder = Path(temp)
        guard = build_guard(folder)

        def one(job):
            kind, seed = job
            try:
                return check(args.qedc.resolve(), guard, folder, seed, codes, kind)
            except (AssertionError, subprocess.TimeoutExpired) as error:
                failed.append(seed)
                print(f'{error}\n', flush=True)
                return 'FAILED'
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as workers:
            for kind in (Program, EarlyProgram):
                results.update(workers.map(one, [(kind, seed) for seed in range(args.seed, args.seed + args.cases)]))
    print('Programs:', dict(results))
    print('Rejected lines:', dict(codes.most_common()))
    print('Failed seeds:', sorted(failed)) if failed else None
    raise SystemExit(bool(failed))


if __name__ == '__main__':
    main()
