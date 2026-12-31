#!/usr/bin/env python3
"""Random programs about lists and trees. Requires macOS or Linux, cc and a built qedc.

    cargo build --release
    python3 tests/chains.py --cases 400 --seed 1
    python3 tests/chains.py --cases 400 --against other/qedc

Nodes own the next ones, a list owns the first, and plain pointers lead into the
middle. A node has two of them: `up` starts with the node in front, and `o` often
leads to one behind, or in a new node to one beside it. Random functions, closures and loops link, cut, move and free parts of
these chains while the plain pointers stay. As in tests/borrow_paths.py, a
rejected line is removed, and what is accepted runs under
tests/ownership_guard.c with and without overwriting freed memory.

`--against` names an older compiler and removes no lines. It counts the programs
that run without a fault and that only the new compiler refuses.

Not generated, because the compiler does not find it: a plain pointer to a single
node that is taken out of its chain and freed. `take_one` resets them. Nor nodes that
a function takes out of a list in a field (`rest(b.list.head)`).
"""
import argparse
import collections
import concurrent.futures
from pathlib import Path
import random
import re
import subprocess
import tempfile

from ownership import END, MODES, PRELOAD, ROOT, build_guard, run

PRELUDE = '''struct N { val: int; own name: str; own next: *N; own kid: *N; up: *N; o: *N; }
struct L { own head: *N; tail: *N; cur: *N; }
struct Box { list: *L; at: *N; }
struct Own { own list: *L; }
fn node(v: int) -> *N { return new N { val: v, name: f"n{v}", next: null, kid: null, up: null, o: null }; }
fn row(v: int) -> *N { let n = node(v); n.next = node(v + 1); n.next.up = n; n.next.next = node(v + 2); n.kid = node(v + 3); n.kid.up = n; return n; }
fn list(v: int) -> *L { let l = new L { head: row(v), tail: null, cur: null }; l.tail = l.head.next.next; return l; }
fn show(n: *N) { if n == null { println("null"); } else { println(n.val, n.name); } }
fn push(l: *L, v: int) { let n = node(v); if l.head == null { l.head = move n; l.tail = l.head; } else if l.tail != null && l.tail.next == null { l.tail.next = move n; l.tail = l.tail.next; } }
fn front(l: *L, v: int) { let n = node(v); n.next = move l.head; l.head = move n; }
fn after(n: *N, v: int) { let m = node(v); m.next = move n.next; n.next = move m; }
fn cut(n: *N) { n.next = null; }
fn prune(n: *N) { n.kid = null; }
fn clear(l: *L) { l.head = null; l.tail = null; l.cur = null; }
fn eat(own n: *N) { println(n.val); }
fn rest(n: *N) -> *N { return move n.next; }
fn last(l: *L) -> *N { let n = l.head; for i in 0..9 { if n != null && n.next != null { n = n.next; } } return n; }
fn find(l: *L, v: int) -> *N { let n = l.head; for i in 0..9 { if n != null && n.val != v { n = n.next; } } return n; }
fn flip(l: *L) { let done: *N = null; let n = move l.head; for i in 0..9 { if n != null { let x = move n.next; n.next = move done; done = move n; n = move x; } } l.head = move done; }
fn again(l: *L) { let a = move l.head; if a != null { a.val += 1; } l.head = move a; }
fn wrap(l: *L, v: int) { let a = move l.head; l.head = new N { val: v, name: f"n{v}", next: move a, kid: null, up: null, o: null }; }
fn pop(l: *L) { let a = move l.head; if a != null { l.head = move a.next; } }
fn grow(v: int, up: *N, o: *N) -> *N { let n = new N { val: v, name: f"n{v}", next: null, kid: null, up: up, o: null }; n.kid = new N { val: v + 1, name: "kid", next: null, kid: null, up: n, o: o }; return n; }
fn take_one(l: *L) { l.tail = null; l.cur = null; if l.head != null && l.head.next != null && l.head.next.kid == null { let d = move l.head.next; l.head.next = move d.next; } }
'''


class Program:
    def __init__(self, rng):
        self.rng, self.count, self.items, self.lines = rng, 0, [], []
        self.lists, self.nodes, self.owned = ['l'], [], []
        for _ in range(rng.randint(0, 2)):
            self.function()
        self.lists, self.nodes, self.owned = ['l', 'k'], ['b.at'], []
        self.lines = ['let l = list(1);', 'let k = list(5);', 'let b = new Box { list: l, at: null };']
        if rng.random() < 0.3:
            self.lines.append('let o = new Own { list: list(9) };')
            self.lists.append('o.list')
        self.lists.append('b.list')
        for _ in range(rng.randint(3, 8)):
            self.lines.append(self.step(0))
        for _ in range(rng.randint(1, 3)):
            self.lines.append(f'show({rng.choice([f"{self.list()}.tail", f"{self.list()}.cur", *self.nodes])});')
        for l in self.lists[:2]:
            self.lines.append(f'if {l}.head != null {{ show({l}.head.o); }}')

    def name(self, prefix):
        self.count += 1
        return f'{prefix}{self.count}'

    def function(self):
        """A function that changes its lists, and often reads one after that."""
        self.lists, self.nodes, self.owned = ['l', 'k'], ['n'], []
        body = [self.step(1) for _ in range(self.rng.randint(1, 3))]
        body += [f'show({self.node()});'] if self.rng.random() < 0.4 else []
        self.items.append(body)

    def list(self):
        return self.rng.choice(self.lists)

    def node(self):
        rng, l = self.rng, self.list()
        options = [f'{l}.{path}' for path in ('head', 'head', 'tail', 'tail', 'cur', 'cur')]
        options += [f'last({l})', f'find({l}, {rng.randint(1, 8)})', 'null'] + self.nodes * 2
        return rng.choice(options)

    def fresh(self):
        return self.rng.choice((f'node({self.rng.randint(10, 20)})', f'row({self.rng.randint(20, 30)})'))

    def link(self, at):
        return f'{at}.{self.rng.choice(("next", "next", "kid"))}'

    def other(self, at):
        """What `at.o` may lead to: often a node right behind."""
        return self.rng.choice((f'{at}.next', f'{at}.kid', f'{at}.up', self.node()))

    def guarded(self, make):
        """A step with a node that is not null."""
        at = self.node()
        while at == 'null':
            at = self.node()
        if '(' in at or self.rng.random() < 0.3:
            name = self.name('x')
            return f'{{ let {name} = {at}; if {name} != null {{ {make(name)} }} }}'
        return f'if {at} != null {{ {make(at)} }}'

    def step(self, depth):
        rng, l = self.rng, self.list()
        if depth == 0 and rng.random() < 0.12:
            name = self.name('p')
            line = f'let {name} = {self.node()};'
            if line.endswith('null;'):
                line = f'let {name} = {l}.head;'
            self.nodes.append(name)
            return line
        if depth == 0 and rng.random() < 0.12:
            name = self.name('w')
            self.owned.append(name)
            return f'let {name} = {rng.choice((f"move {l}.head", self.fresh()))};'
        plain = lambda: rng.choice((f'{l}.tail', f'{l}.cur', f'{l}.cur', *(['b.at'] if 'b.at' in self.nodes else [])))
        options = [f'{plain()} = {self.node()};' for _ in range(5)] + [f'{plain()} = null;'] * 2
        options += [f'push({l}, {rng.randint(30, 40)});', f'front({l}, {rng.randint(40, 50)});', f'clear({l});', f'flip({l});', f'take_one({l});']
        options += [f'again({l});', f'wrap({l}, {rng.randint(60, 70)});', f'pop({l});']
        options += [f'{l}.head = null;', f'{l}.head = {self.fresh()};', f'{l}.tail = last({l});', f'show({self.node()});']
        options += [self.guarded(lambda at: f'{self.link(at)} = {rng.choice(("null", self.fresh()))};') for _ in range(4)]
        options += [self.guarded(lambda at: f'{rng.choice(("cut", "prune", "show"))}({at});'), self.guarded(lambda at: f'after({at}, {rng.randint(50, 60)});')]
        options += [self.guarded(lambda at: f'if {at}.next == null {{ {at}.next = {self.fresh()}; {rng.choice((l + ".tail = " + at + ".next;", ""))} }}')]
        options += [self.guarded(lambda at: f'free({self.link(at)});'), self.guarded(self.moved), self.guarded(self.moved)]
        # `up` leads to the front, `o` anywhere.
        options += [self.guarded(lambda at: f'{at}.o = {self.other(at)};') for _ in range(4)]
        options += [self.guarded(lambda at: f'show({at}.o);'), self.guarded(lambda at: f'{at}.o = null;')]
        options += [self.guarded(self.led_behind) for _ in range(4)]
        options += [self.guarded(self.beside) for _ in range(3)] + [self.put_back(l) for _ in range(2)]
        for w in self.owned:
            options += [f'{w} = null;', f'eat({w});', f'{l}.head = move {w};', f'if {w} != null {{ {self.link(w)} = null; }}', f'if {w} != null {{ {plain()} = {self.link(w)}; }}']
            options += [self.guarded(lambda at: f'if {at}.next == null {{ {at}.next = move {w}; }}')]
        options += [f'f{i}({l}, {self.list()}, {self.node()});' for i in range(len(self.items)) if depth == 0 for _ in range(4)]
        if depth < 2:
            f = self.name('c')
            options += [f'if {l}.cur == null {{ {self.step(2)} }} else {{ {self.step(2)} }}', f'for i in 0..2 {{ {self.step(2)} }}',
                        f'let {f} = fn() {{ {self.step(2)} }}; {f}();']
        return rng.choice(options)

    def led_behind(self, at):
        """A node points at one behind it, and then loses it or not."""
        rng, link = self.rng, self.link(at)
        to = rng.choice((link, f'last({self.list()})'))
        ends = (f'{link} = null;', f'{link} = {self.fresh()};', f'cut({at});', f'{at}.o = null; {link} = null;', '')
        return f'{at}.o = {to}; {rng.choice(ends)}'

    def beside(self, at):
        """A new node points at one beside it or in front, and that goes or not."""
        rng, (link, side) = self.rng, self.rng.sample((f'{at}.next', f'{at}.kid'), 2)
        to, v = rng.choice((side, side, at, f'{at}.up')), rng.randint(80, 90)
        made = rng.choice((f'new N {{ val: {v}, name: "new", next: null, kid: null, up: {to}, o: null }}', f'grow({v}, {at}, {to})', f'grow({v}, {to}, null)'))
        read = rng.choice((f'show({link}.up);', f'if {link}.kid != null {{ show({link}.kid.o); }}'))
        return f'{link} = {made}; {rng.choice((f"{side} = null;", f"{side} = null;", ""))} if {link} != null {{ {read} }}'

    def put_back(self, l):
        """The first node points behind itself while a function takes it out."""
        rng = self.rng
        call = rng.choice((f'again({l});', f'wrap({l}, {rng.randint(60, 70)});', f'pop({l}); if {l}.head == null {{ {l}.head = row(90); }}'))
        first = f'{l}.head'
        cut = rng.choice((f'{first}.next = null;', f'if {first}.next != null {{ {first}.next.next = null; }}'))
        return f'if {first} != null && {first}.next != null {{ {rng.choice((first, first + ".next"))}.o = {first}.next.next; {call} {cut} show({first}.o); if {first}.next != null {{ show({first}.next.o); }} }}'

    def moved(self, at):
        """Takes a part out of its chain, and then it goes somewhere."""
        rng, name, l = self.rng, self.name('r'), self.list()
        behind = f'move {self.link(at)}'
        source = rng.choice((behind, f'rest({at})' if at.count('.') < 2 else behind, f'move {l}.head'))
        ends = ('', '', f'{name} = null;', f'eat({name});', f'{l}.head = move {name};', f'if {name} != null {{ {name}.next = null; }}',
                f'if {name} != null {{ {l}.cur = {name}; }}', f'if {at}.next == null {{ {at}.next = move {name}; }}',
                f'let m = node(70); m.next = move {name}; if {at}.next == null {{ {at}.next = move m; }}')
        return f'let {name} = {source}; {rng.choice(ends)}'

    def render(self):
        """The source, and for each line where it came from."""
        text, places = PRELUDE.splitlines(), [None] * PRELUDE.count('\n')
        for index, lines in enumerate([*self.items, self.lines]):
            main = lines is self.lines
            head = 'fn main() {' if main else f'fn f{index}(l: *L, k: *L, n: *N) {{'
            text += [head, *(f'    {line}' for line in lines), *([f'    println("{END}");'] if main else []), '}']
            places += [None, *((lines, at) for at in range(len(lines))), *[None] * (1 + main)]
        return '\n'.join(text) + '\n', places


def accepted(qedc, program, entry, binary, flags, codes):
    """Removes rejected lines until the program compiles."""
    while program.lines:
        source, places = program.render()
        entry.write_text(source)
        built = run([qedc, 'build', entry, *flags, '-o', binary])
        if built.returncode == 0:
            return source
        text = (built.stdout + built.stderr).decode()
        code, line = re.search(r'error\[(E\d+)\]', text), re.search(r'closure at line (\d+)', text) or re.search(r'\.qed:(\d+):', text)
        place = places[int(line.group(1)) - 1] if line else None
        if 'panicked at' in text or not code or not place:
            raise AssertionError(f'compiler failure\n{text}\n{source}')
        codes[code.group(1)] += 1
        lines, at = place
        name = re.match(r'let (\w+) = ', lines.pop(at))
        if name:
            lines[:] = [line for line in lines if not re.search(rf'\b{name.group(1)}\b', line)]
    return None


def outcome(binary, guard):
    """How the program runs, and an error text if it touches freed memory."""
    keep = run([binary], **{PRELOAD: str(guard)}, GUARD_KEEP='1')
    wipe = run([binary], **{PRELOAD: str(guard)})
    counts = re.search(rb'guard leaked=(-?\d+) double=(\d+) foreign=(\d+)', wipe.stderr)
    fault = re.search(rb'guard fault=(\d+)', wipe.stderr)
    same = (keep.stdout, keep.returncode) == (wipe.stdout, wipe.returncode)
    bad_frees = counts and counts.group(2, 3) != (b'0', b'0')
    crashed = int(fault.group(1)) >= 4096 if fault else not counts
    if not same or bad_frees or crashed:
        return 'wrong', f'same output {same}, {wipe.stderr[-200:]!r}, status {wipe.returncode}'
    return ('null pointer' if fault else 'clean' if END.encode() in wipe.stdout else 'stopped by a check'), ''


def check(args, guard, folder, seed, codes):
    program = Program(random.Random(seed))
    entry, binary, flags = folder / f'n{seed}.qed', folder / f'n{seed}', MODES[seed % len(MODES)]
    if args.against:
        source, _ = program.render()
        entry.write_text(source)
        if run([args.against, 'build', entry, *flags, '-o', binary]).returncode:
            return 'refused by both or by the old one'
        kind, _ = outcome(binary, guard)
        built = run([args.qedc, 'build', entry, *flags, '-o', binary])
        text = (built.stdout + built.stderr).decode()
        if built.returncode and kind == 'clean' and args.show:
            print(f'seed {seed}: {text}\n{source}', flush=True)
        return f'{kind}, {"refused" if built.returncode else "accepted"}'
    source = accepted(args.qedc, program, entry, binary, flags, codes)
    if source is None:
        return 'dropped'
    kind, error = outcome(binary, guard)
    if error:
        raise AssertionError(f'seed {seed}: {error}\n{source}')
    return kind


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target/release/qedc')
    parser.add_argument('--against', type=Path, help='an older compiler to compare with')
    parser.add_argument('--show', action='store_true', help='print the programs that only the new compiler refuses')
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--cases', type=int, default=200)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    args.qedc = args.qedc.resolve()
    codes, results, failed = collections.Counter(), collections.Counter(), []
    with tempfile.TemporaryDirectory(dir=ROOT / 'target') as temp:
        folder = Path(temp)
        guard = build_guard(folder)

        def one(seed):
            try:
                return check(args, guard, folder, seed, codes)
            except subprocess.TimeoutExpired:
                return 'timeout'
            except AssertionError as error:
                failed.append(seed)
                print(f'{error}\n', flush=True)
                return 'FAILED'
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as workers:
            results.update(workers.map(one, range(args.seed, args.seed + args.cases)))
    print('Programs:', dict(results))
    print('Rejected lines:', dict(codes.most_common()))
    print('Failed seeds:', sorted(failed)) if failed else None
    raise SystemExit(bool(failed))


if __name__ == '__main__':
    main()
