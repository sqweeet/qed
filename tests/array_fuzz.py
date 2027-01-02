#!/usr/bin/env python3
"""Random programs on inline arrays in `extern struct`s.

    cargo build --release
    python3 tests/array_fuzz.py --seed 1 --cases 60

A model in Python runs every program and knows what it prints. Objects have
several names, and elements are written by index, through pointers, in nested
structs, in loops and in functions. The last statement of each program claims
something that is true or false: a true claim must not be refuted, and a false
one must stop the program or be a compile error. Each case runs through both
backends, with and without the optimizer.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXE = '.exe' if os.name == 'nt' else ''
MODES = [[], ['--no-opt'], ['--backend', 'asm'], ['--backend', 'asm', '--no-opt']]
BITS = {'u8': (8, False), 'i16': (16, True), 'i32': (32, True), 'int': (64, True), 'u64': (64, False)}
TYPES = {
    'Cell': [('x', 'i16'), ('tag', 'u8')],
    'Row': [('id', 'u8'), ('cells', ('Cell', 3)), ('sum', 'i32')],
    'Head': [('kind', 'u8'), ('data', ('u8', 5)), ('n', ('int', 3)), ('big', ('u64', 2)), ('rows', ('Row', 2)),
             ('last', 'i32'), ('cell', 'Cell')],
}
HELPERS = '''fn same(i: int) -> int { if os.args().len > 90 { return i + 1; } return i; }
fn put(h: *Head, i: int, x: int) { h.n[i] = x; h.rows[1].cells[i].x = x as i16; }
fn sum(h: *Head) -> int { let s = 0; for x in h.n { s = s + x; } return s; }
fn swap(a: *Head, b: *Head, i: int) { let t = a.n[i]; a.n[i] = b.n[i]; b.n[i] = t; a.data = b.data; }
'''


def show_type(ty):
    return f'{ty[0]}[{ty[1]}]' if isinstance(ty, tuple) else ty


def wrap(ty, x):
    bits, signed = BITS[ty]
    x &= (1 << bits) - 1
    return x - (1 << bits) if signed and x >> (bits - 1) else x


def make(rng, ty):
    if isinstance(ty, tuple):
        return [make(rng, ty[0]) for _ in range(ty[1])]
    if ty in TYPES:
        return {name: make(rng, of) for name, of in TYPES[ty]}
    return wrap(ty, rng.choice([rng.randrange(6), rng.getrandbits(64)]))


def literal(ty, x):
    if isinstance(ty, tuple):
        if x == [x[0]] * ty[1]:
            return f'[{literal(ty[0], x[0])}; {ty[1]}]'
        return '[' + ', '.join(literal(ty[0], e) for e in x) + ']'
    if ty in TYPES:
        return f'{ty} {{ ' + ', '.join(f'{n}: {literal(of, x[n])}' for n, of in TYPES[ty]) + ' }'
    return '(-9223372036854775807 - 1)' if x == -1 << 63 else str(x)


def printed(ty, x):
    if isinstance(ty, tuple):
        return '[' + ', '.join(printed(ty[0], e) for e in x) + ']'
    if ty in TYPES:
        return f'{ty} {{ ' + ', '.join(f'{n}: {printed(of, x[n])}' for n, of in TYPES[ty]) + ' }'
    return str(x)


class Program:
    def __init__(self, rng):
        self.rng, self.body, self.out = rng, [], []
        # `a` and `b` are values, `p` and `q` objects, and `r` is `p` again.
        self.objects = {name: make(rng, 'Head') for name in 'abpq'}
        for name, x in self.objects.items():
            self.body.append(f'let {name} = {"new " * (name in "pq")}{literal("Head", x)};')
        self.body.append('let r = p;')
        self.objects['r'] = self.objects['p']
        self.count = 0

    def index(self, i):
        return self.rng.choice([str(i), str(i), f'same({i})'])

    def place(self, whole=0.1):
        """A path, the object and key that it leads to, and the type."""
        name = self.rng.choice('abpqr')
        holder, key, ty, path = self.objects, name, 'Head', name
        while ty not in BITS and (path == name or self.rng.random() >= whole):
            here = holder[key]
            if isinstance(ty, tuple):
                i = self.rng.randrange(ty[1])
                pointer = '.ptr' if self.rng.random() < 0.15 else ''
                holder, key, path, ty = here, i, f'{path}{pointer}[{self.index(i)}]', ty[0]
            else:
                key, ty = self.rng.choice(TYPES[ty])
                holder, path = here, f'{path}.{key}'
        return path, holder, key, ty

    def step(self):
        rng, objects = self.rng, self.objects
        kind = rng.randrange(12)
        if kind < 5:
            path, holder, key, ty = self.place()
            holder[key] = make(rng, ty)
            self.body.append(f'{path} = {literal(ty, holder[key])};')
        elif kind == 5:
            path, holder, key, ty = self.place(0)
            by = rng.randrange(1, 100)
            holder[key] = wrap(ty, holder[key] + by)
            self.body.append(f'{path} += {by};')
        elif kind == 6:
            left, right = self.place(0.4), self.place(0.4)
            for _ in range(200):
                if left[3] == right[3]:
                    left[1][left[2]] = copy.deepcopy(right[1][right[2]])
                    self.body.append(f'{left[0]} = {right[0]};')
                    break
                right = self.place(0.4)
        elif kind == 7:
            a, b = rng.sample('ab', 2)
            objects[a] = copy.deepcopy(objects[b])
            self.body.append(f'{a} = {b};')
        elif kind == 8:
            name, i, x = rng.choice('pqr'), rng.randrange(3), rng.getrandbits(20)
            objects[name]['n'][i] = x
            objects[name]['rows'][1]['cells'][i]['x'] = wrap('i16', x)
            self.body.append(f'put({name}, {self.index(i)}, {x});')
        elif kind == 9:
            a, b, i = *(rng.choice('pqr') for _ in 'ab'), rng.randrange(3)
            x, y = objects[a], objects[b]
            x['n'][i], y['n'][i] = y['n'][i], x['n'][i]
            x['data'] = list(y['data'])
            self.body.append(f'swap({a}, {b}, {self.index(i)});')
        elif kind == 10:
            name, by = rng.choice('abpqr'), rng.randrange(1, 9)
            data = objects[name]['data']
            data[:] = [wrap('u8', x + i * by) for i, x in enumerate(data)]
            self.body.append(f'for i, x in {name}.data {{ {name}.data[i] = x + (i * {by}) as u8; }}')
        else:
            path, holder, key, ty = self.place(0.3)
            self.count += 1
            self.body.append(f'let v{self.count} = {path};')
            objects[f'v{self.count}'] = copy.deepcopy(holder[key])
            self.body.append(f'println(f"{{v{self.count}}} {{{path} == v{self.count}}}");')
            self.out.append(printed(ty, holder[key]) + ' true')

    def claim(self):
        """The last statement, and whether it holds."""
        rng = self.rng
        if rng.random() < 0.15:
            name, (field, (_, size)) = rng.choice('abpqr'), rng.choice([f for f in TYPES['Head'] if isinstance(f[1], tuple)])
            i = rng.choice([-1, 0, size - 1, size, size + 1])
            return f'let end = {name}.{field}[{self.index(i)}];', 0 <= i < size
        if rng.random() < 0.15:
            name = rng.choice('pqr')
            total = wrap('int', sum(self.objects[name]['n']) + rng.choice([0, 1]))
            return f'prove(sum({name}) == {literal("int", total)});', total == wrap('int', sum(self.objects[name]['n']))
        path, holder, key, ty = self.place(0)
        x = holder[key] if rng.random() < 0.5 else make(rng, ty)
        # A contract does not call C (`E0411`): what hides an index runs before it.
        calls = re.findall(r'same\(\d\)', path)
        for i, call in enumerate(calls):
            self.body.append(f'let at{i} = {call};')
            path = path.replace(call, f'at{i}', 1)
        return f'prove({path} == {literal(ty, x)});', holder[key] == x


def program(rng):
    made = Program(rng)
    for _ in range(rng.randrange(1, 14)):
        made.step()
    claim, holds = made.claim()
    names = 'abpq'
    made.body.append(claim)
    for name in names:
        made.body.append(f'println(f"{{{name}}}");')
        made.out.append(printed('Head', made.objects[name]))
    structs = ''.join(f'extern struct {name} {{ ' + ' '.join(f'{n}: {show_type(t)};' for n, t in fields) + ' }\n'
                      for name, fields in TYPES.items())
    source = 'import std/os;\n' + structs + HELPERS + 'fn main() {\n' + ''.join(f'    {line}\n' for line in made.body) + '}\n'
    return source, '\n'.join(made.out) + '\n', holds


def problem(qedc, path, flags, expected, holds):
    done = subprocess.run([qedc, 'run', *flags, path], capture_output=True, text=True, timeout=120)
    text = done.stdout + done.stderr
    if holds:
        return None if done.returncode == 0 and done.stdout == expected else text
    stopped = 'CONTRACT VIOLATION' in text or any(f'error[{code}]' in text for code in ('E0400', 'E0401', 'E0402'))
    return None if done.returncode != 0 and stopped else 'a false claim went through\n' + text


def case(job):
    qedc, seed, root = job
    source, expected, holds = program(random.Random(seed))
    path = root / f'case{seed}.qed'
    path.write_text(source, encoding='utf-8')
    for flags in MODES:
        text = problem(qedc, path, flags, expected, holds)
        if text is not None:
            return f'-- seed {seed} {flags}, expected ({holds}):\n{expected}-- found:\n{text}\n{source}'
    path.unlink()
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target' / 'release' / ('qedc' + EXE))
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--cases', type=int, default=60)
    parser.add_argument('--jobs', type=int, default=os.cpu_count())
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='qed-array-') as root:
        jobs = [(options.qedc.resolve(), options.seed * 1_000_000 + i, Path(root)) for i in range(options.cases)]
        with ThreadPoolExecutor(options.jobs) as pool:
            found = [text for text in pool.map(case, jobs) if text]
    print(f'{options.cases} programs, {len(found)} wrong')
    if found:
        print(*(text.split('\n', 1)[0] for text in found), sep='\n')
        print(min(found, key=len))
        sys.exit(1)


if __name__ == '__main__':
    main()
