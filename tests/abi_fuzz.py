#!/usr/bin/env python3
"""Passes random C structs, enums and narrow numbers between QED and C by value.

    cargo build --release
    python3 tests/abi_fuzz.py --seed 1 --cases 100

Each program declares a few `extern struct`s with nested structs and inline
arrays, and the same types in C. QED calls C functions, and C calls QED
functions, with up to eight integers or structs and eight floats, so that many
arguments land on the stack. Every C function is also called through a variable
and handed back to C as a callback. Both sides print what they receive. The expected
text comes from the values in this file, with and without the optimizer.
Only the C backend passes structs by value, so the others are not tested.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXE = '.exe' if os.name == 'nt' else ''
C_TYPES = {'u8': 'uint8_t', 'i8': 'int8_t', 'i16': 'int16_t', 'u16': 'uint16_t', 'i32': 'int32_t', 'u32': 'uint32_t',
           'int': 'int64_t', 'u64': 'uint64_t', 'f32': 'float', 'float': 'double', 'bool': 'bool'}
FLOATS = ['f32', 'float']
NARROW = ['u8', 'i8', 'i16', 'u16', 'i32', 'u32', 'bool']
MODES = [[], ['--no-opt']]
PRELUDE = '''#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
'''


class Gen:
    def __init__(self, rng):
        self.rng = rng
        # Name of a struct to its fields: name, type and length (0: no array).
        self.structs = {}
        # Name of an enum to the numbers of its variants V0, V1, ...
        self.enums = {}

    def enum(self):
        rng = self.rng
        small = [-1, 0, 1, 2, 127, 128, 255, 256, -128, -129, 65535, -32769, 2**31 - 1, -2**31, rng.randint(-2**31, 2**31 - 1)]
        # Without a negative number the C type is unsigned.
        pool = [n for n in small if n >= 0] if rng.random() < 0.3 else small
        self.enums[f'E{len(self.enums)}'] = rng.sample(pool, rng.randint(1, 5))

    def struct(self):
        rng = self.rng
        style = rng.random()
        # Structs of only floats go to vector registers.
        pool = ['f32'] if style < 0.15 else ['float'] if style < 0.3 else ['u8', 'u8', 'i16'] if style < 0.4 else list(C_TYPES)
        fields = []
        for index in range(rng.randint(1, 4)):
            nested = self.structs and rng.random() < 0.3
            ty = rng.choice(list(self.structs) if nested else pool)
            count = rng.choice([0, 0, 1, 2, 3, 4, 5, 7, 16, rng.randint(1, 40)])
            if ty == 'bool' or nested and self.has_bool(ty):
                count = 0
            fields.append((f'f{index}', ty, min(count, 3) if nested else count))
        self.structs[f'S{len(self.structs)}'] = fields

    def has_bool(self, ty):
        return ty == 'bool' or any(self.has_bool(t) for _, t, _ in self.structs.get(ty, []))

    def size(self, ty):
        return sum(self.size(t) * max(n, 1) for _, t, n in self.structs[ty]) if ty in self.structs else 1

    def value(self, ty):
        rng = self.rng
        if ty in self.structs:
            return [[self.value(t) for _ in range(n)] if n else self.value(t) for _, t, n in self.structs[ty]]
        if ty in self.enums:
            return rng.choice(self.enums[ty])
        if ty == 'bool':
            return rng.random() < 0.5
        if ty in FLOATS:
            return rng.randint(-999, 999) + 0.5
        bits = 64 if ty == 'int' else int(ty[1:])
        return rng.getrandbits(bits) - (0 if ty[0] == 'u' else 1 << (bits - 1))

    def show(self, ty, value):
        """The value as QED prints it."""
        if ty in self.enums:
            return f'V{self.enums[ty].index(value)}'
        if ty not in self.structs:
            return str(value).lower()
        fields = [f'{name}: ' + (f'[{", ".join(self.show(t, x) for x in v)}]' if n else self.show(t, v))
                  for (name, t, n), v in zip(self.structs[ty], value)]
        return f'{ty} {{ {", ".join(fields)} }}'

    def literal(self, ty, value):
        return f'{ty}.{self.show(ty, value)}' if ty in self.enums else self.show(ty, value)

    def c_value(self, ty, value):
        if ty in self.enums:
            return f'{ty}_{self.show(ty, value)}'
        if ty in self.structs:
            fields = ['{' + ', '.join(self.c_value(t, x) for x in v) + '}' if n else self.c_value(t, v)
                      for (_, t, n), v in zip(self.structs[ty], value)]
            return f'{{{", ".join(fields)}}}'
        if ty in FLOATS or ty == 'bool':
            return str(value).lower()
        return f'{value}ULL' if value >= 0 else f'({value + 1}LL - 1)'

    def c_print(self, ty, place):
        if ty in self.structs:
            return f'show_{ty}(&{place});'
        if ty in self.enums:
            return f'fputs(name_{ty}({place}), stdout);'
        if ty == 'bool':
            return f'fputs({place} ? "true" : "false", stdout);'
        if ty in FLOATS:
            return f'printf("%.1f", (double){place});'
        sign, wide = ('PRIu64', 'uint64_t') if ty[0] == 'u' else ('PRIi64', 'int64_t')
        return f'printf("%" {sign}, ({wide}){place});'

    def c_enum(self, name):
        variants = ', '.join(f'{name}_V{i} = {n if n > -2**31 else "-2147483647 - 1"}' for i, n in enumerate(self.enums[name]))
        cases = ' '.join(f'case {name}_V{i}: return "V{i}";' for i in range(len(self.enums[name])))
        return (f'typedef enum {{ {variants} }} {name};\n'
                f'static const char *name_{name}({name} x) {{ switch (x) {{ {cases} default: return "?"; }} }}')

    def c_struct(self, name):
        fields = ' '.join(f'{C_TYPES.get(t, t)} {f}{f"[{n}]" if n else ""};' for f, t, n in self.structs[name])
        lines = [f'typedef struct {{ {fields} }} {name};', f'static void show_{name}(const {name} *p) {{',
                 f'    fputs("{name} {{ ", stdout);']
        for index, (field, ty, count) in enumerate(self.structs[name]):
            lines.append(f'    fputs("{", " if index else ""}{field}: {"[" if count else ""}", stdout);')
            if count:
                lines.append(f'    for (int i = 0; i < {count}; i++) {{ if (i) fputs(", ", stdout); '
                             f'{self.c_print(ty, f"p->{field}[i]")} }} fputs("]", stdout);')
            else:
                lines.append(f'    {self.c_print(ty, f"p->{field}")}')
        return '\n'.join([*lines, '    fputs(" }", stdout);', '}'])

    def params(self, passed):
        """Up to eight integers or structs and up to eight floats."""
        rng = self.rng
        whole = [rng.choice(passed) if rng.random() < 0.4 else rng.choice(NARROW + ['int', 'u64', *self.enums])
                 for _ in range(rng.choice([rng.randint(1, 8), 8]))]
        types = whole + [rng.choice(FLOATS) for _ in range(rng.choice([0, rng.randint(0, 8), 8]))]
        rng.shuffle(types)
        return types


def program(rng):
    gen = Gen(rng)
    for _ in range(rng.randint(1, 4)):
        gen.struct()
    for _ in range(rng.randint(1, 3)):
        gen.enum()
    passed = [name for name in gen.structs if gen.size(name) < 700]
    if not passed:
        return program(rng)
    qed, c, body, want = [], [PRELUDE], [], []
    for name, fields in gen.structs.items():
        qed.append(f'extern struct {name} {{ ' + ' '.join(f'{f}: {t}{f"[{n}]" if n else ""};' for f, t, n in fields) + ' }')
        qed.append(f'extern fn size_{name}() -> int;')
        c += [gen.c_struct(name), f'int64_t size_{name}(void) {{ return sizeof({name}); }}']
        body.append(f'println(size_{name}() == size_of<{name}>());')
        want.append('true')
    for name, numbers in gen.enums.items():
        qed.append(f'enum {name} {{ ' + ', '.join(f'V{i} = {n}' for i, n in enumerate(numbers)) + ' }')
        c.append(gen.c_enum(name))
    for index in range(5):
        types = gen.params(passed)
        result = rng.choice(passed if rng.random() < 0.6 else [*C_TYPES, *gen.enums])
        values, back = [gen.value(t) for t in types], gen.value(result)
        shown = [gen.show(t, v) for t, v in zip(types, values)]
        texts = [gen.literal(t, v) for t, v in zip(types, values)]
        params = ', '.join(f'p{i}: {t}' for i, t in enumerate(types))
        c_params = ', '.join(f'{C_TYPES.get(t, t)} p{i}' for i, t in enumerate(types))
        c_result = C_TYPES.get(result, result)
        c_line = 'fputs("\\n", stdout);'
        # C is called. It overwrites its parameters, which are copies.
        qed.append(f'extern fn take_{index}({params}) -> {result};')
        c += [f'{c_result} take_{index}({c_params}) {{',
              *(f'    {gen.c_print(t, f"p{i}")} {c_line} memset(&p{i}, 0, sizeof p{i});' for i, t in enumerate(types)),
              f'    fflush(stdout); {c_result} back = {gen.c_value(result, back)}; return back;', '}']
        body += [f'let a{index}_{i}: {t} = {text};' for i, (t, text) in enumerate(zip(types, texts))]
        args = ', '.join(f'a{index}_{i}' for i in range(len(types)))
        body.append(f'println(take_{index}({args}));')
        body += [f'println(a{index}_{i});' for i in range(len(types))]
        want += [*shown, gen.show(result, back), *shown]
        # Through a variable, where an `i32` of C is an `int`.
        args = ', '.join(f'a{index}_{i}{" as int" if t == "i32" else ""}' for i, t in enumerate(types))
        body.append(f'let f{index} = take_{index}; println(f{index}({args}));')
        want += [*shown, gen.show(result, back)]
        # C calls.
        qed += [f'extern fn call_{index}(f: fn({", ".join(types)}) -> {result}) -> int;',
                f'fn give_{index}({params}) -> {result} {{',
                *(f'    println(p{i});' for i in range(len(types))), f'    return {gen.literal(result, back)};', '}']
        c += [f'int64_t call_{index}({c_result} (*f)({c_params})) {{',
              *(f'    {C_TYPES.get(t, t)} p{i} = {gen.c_value(t, v)};' for i, (t, v) in enumerate(zip(types, values))),
              f'    {c_result} r = f({", ".join(f"p{i}" for i in range(len(types)))});',
              f'    {gen.c_print(result, "r")} {c_line} fflush(stdout); return {index};', '}']
        body.append(f'println(call_{index}(give_{index}));')
        want += [*shown, gen.show(result, back), str(index)]
        # C calls a function of its own that went through QED.
        body.append(f'println(call_{index}(take_{index}));')
        want += [*shown, gen.show(result, back), str(index)]
    # Copies between lists, arrays and the heap.
    name = rng.choice(passed)
    one, two = gen.show(name, gen.value(name)), gen.show(name, gen.value(name))
    body += [f'let list = new_vec<{name}>(); list.push({one}); list.push({two});',
             'for i in 0..9 { list.push(list[1]); }', f'let row = [list[0], {two}]; let heap = new {one};',
             'println(list[0]); println(list[10]); row[0] = row[1]; println(row); println(heap);']
    want += [one, two, f'[{two}, {two}]', one]
    main = ['fn main() {', *(f'    {line}' for line in body), '}', '']
    return '\n'.join(['import std.vec { new_vec };', *qed, *main]), '\n'.join([*c, '']), '\n'.join([*want, ''])


def check(options, seed):
    source, native, want = program(random.Random(seed))
    with tempfile.TemporaryDirectory() as root:
        root = Path(root)
        (root / 'main.qed').write_text(source, encoding='utf-8')
        (root / 'native.c').write_text(native, encoding='utf-8')
        for mode in MODES:
            command = [options.qedc, 'run', *mode, root / 'main.qed', root / 'native.c']
            try:
                done = subprocess.run(command, capture_output=True, text=True, timeout=120)
            except subprocess.TimeoutExpired:
                return keep(seed, source, native, f'{mode}: no end after 120 seconds')
            if done.returncode or done.stdout != want:
                pairs = zip(want.splitlines() + [''], done.stdout.splitlines() + [''])
                line = next(((n, a, b) for n, (a, b) in enumerate(pairs, 1) if a != b), (0, '', ''))
                text = f'{mode}: exit {done.returncode}, line {line[0]} is {line[2]!r}, not {line[1]!r}\n{done.stderr[:1500]}'
                return keep(seed, source, native, text)
    return None


def keep(seed, source, native, text):
    kept = Path(tempfile.gettempdir()) / f'abi_fuzz_{seed}'
    kept.with_suffix('.qed').write_text(source, encoding='utf-8')
    kept.with_suffix('.c').write_text(native, encoding='utf-8')
    return f'seed {seed} ({kept}.qed) {text}'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--cases', type=int, default=100)
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--qedc', default=str(ROOT / 'target' / 'release' / f'qedc{EXE}'))
    options = parser.parse_args()
    seeds = range(options.seed, options.seed + options.cases)
    with ThreadPoolExecutor(options.jobs) as pool:
        wrong = [text for text in pool.map(lambda seed: check(options, seed), seeds) if text]
    for text in wrong[:10]:
        print(text)
    print(f'{options.cases} programs, {len(wrong)} wrong')
    return 1 if wrong else 0


if __name__ == '__main__':
    sys.exit(main())
