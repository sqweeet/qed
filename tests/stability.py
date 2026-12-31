#!/usr/bin/env python3
"""Deterministic end-to-end stability checks. Requires a built qedc and a native linker.

    cargo build --release
    python3 tests/stability.py
    python3 tests/stability.py --seed 913 --cases 2000 --qedc target/debug/qedc

Every compiler invocation and native program has a timeout. Only generated
well-typed programs are executed. Mutated sources are passed to verify only.
"""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXE = '.exe' if os.name == 'nt' else ''
MODES = ((), ('--no-opt',), ('--backend', 'asm'), ('--backend', 'asm', '--no-opt'), ('--safe', '--safe-seed', '1337'),
         ('--safe', '--safe-seed', '42', '--no-opt'))
MIN, MAX = -(1 << 63), (1 << 63) - 1


def run(argv, stdin=b'', codes=(0,)):
    proc = subprocess.run(argv, input=stdin, capture_output=True, timeout=30)
    if proc.returncode not in codes or b'panicked at' in proc.stderr:
        raise RuntimeError(f'{argv} exited {proc.returncode}\n{proc.stderr[:1500]!r}\n{proc.stdout[:500]!r}')
    return proc


def report(proc):
    data = json.loads(proc.stdout)
    if data['ok'] is not (proc.returncode == 0):
        raise AssertionError(data)
    if not data['ok'] and not data['errors'][0]['code'].startswith('E'):
        raise AssertionError(data)
    return data


def verify_mutations(qedc, root, count, rng):
    # Real editing states, including mid-codepoint truncation and unclosed literals.
    sources = [
        b'fn main() -> int { let a = [1, 2, 3]; for v in a { println(v); } return 0; }',
        b'struct Pair<T> { a:T; b:T; } fn pick(p: Pair<int>) -> int { return p.a; }',
        'fn show(x: int) { println(f"Привет 🌍 {x + 1}"); }'.encode(),
        b'enum Color { Red, Green, Blue } fn check(n: int) requires n >= 0 { prove(n >= 0); }',
        b'fn run(n: int) -> int { let x = 0; while x < n { x += 1; } return x; }',
    ]
    cases = list(dict.fromkeys(s[:i] for s in sources for i in range(len(s))))
    pieces = (b'(', b')', b'{', b']', b'?', b'"', b'\\', b'//', b'/*', b'\0',
              b'\xff', b'\r\n', b'>', b'&&', b'-9223372036854775808', b'::', b'')
    for _ in range(count):
        src = rng.choice(sources)
        for _ in range(rng.randint(1, 4)):
            start = rng.randrange(len(src) + 1)
            src = src[:start] + rng.choice(pieces) + src[start + rng.randrange(5):]
        cases.append(src)

    def check(pair):
        i, src = pair
        path = root / f'edit-{i}.qed'
        path.write_bytes(src)
        try:
            result = report(run([qedc, 'verify', path, '--strict', '--json'], codes=(0, 1)))
            return result['ok']
        except Exception as e:
            raise AssertionError(f'edit {i}, source {src!r}') from e
        finally:
            path.unlink()
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as workers:
        accepted = sum(workers.map(check, enumerate(cases)))
    print(f'Editor inputs: {len(cases)} JSON reports ({accepted} valid, {len(cases)-accepted} rejected)')


def signed(n):
    return (n - MIN) % (1 << 64) + MIN


def operation(op, a, b):
    if op in ('/', '%'):
        q = abs(a) // abs(b)
        if (a < 0) != (b < 0):
            q = -q
        return signed(q if op == '/' else a - q * b)
    return signed({'+': int.__add__, '-': int.__sub__, '*': int.__mul__,
                   '^': int.__xor__, '|': int.__or__, '&': int.__and__,
                   '<<': int.__lshift__, '>>': int.__rshift__}[op](a, b))


def expression(rng, depth):
    if not depth or rng.random() < 0.13:
        if rng.choice((True, False)):
            return 'x', lambda x, y: x
        return 'y', lambda x, y: y
    op = rng.choice(('+', '-', '*', '/', '%', '&', '^', '|', '<<', '>>'))
    left, f = expression(rng, depth - 1)
    right, g = expression(rng, depth - 1)
    if op in ('/', '%'):
        right, g = f'({right} | 1)', lambda x, y, g=g: g(x, y) | 1
    if op in ('<<', '>>'):
        right, g = f'({right} & 63)', lambda x, y, g=g: g(x, y) & 63
    return f'({left} {op} {right})', lambda x, y: operation(op, f(x, y), g(x, y))


def arithmetic(count, rng):
    pairs = [(MIN, -1), (MAX, 1), (0, 0), (1, MIN), (-1, MAX), (MAX, MIN)]
    pairs += [(rng.randint(MIN, MAX), rng.randint(MIN, MAX)) for _ in range(count)]
    exprs = [expression(rng, 4) for _ in range(24)]
    exprs += [('(x / (y | 1))', lambda x, y: operation('/', x, y | 1)),
              ('(x % (y | 1))', lambda x, y: operation('%', x, y | 1))]
    body = '\n'.join(f'        println({text});' for text, _ in exprs)
    src = '''import std.io;
import std.str as text;
fn main() {
    for i in 0..COUNT {
        let x = text.to_int(io.read_line(24));
        let y = text.to_int(io.read_line(24));
BODY
    }
}
'''.replace('COUNT', str(len(pairs))).replace('BODY', body)
    stdin = ''.join(f'{a}\n{b}\n' for a, b in pairs).encode()
    expected = [str(f(a, b)) for a, b in pairs for _, f in exprs]
    return src, stdin, expected


def documents(count, rng):
    inputs, expected = [], []
    for _ in range(count):
        n = rng.randint(-10**12, 10**12)
        values = [rng.choice([1, -9, True, None, '🌍']) for _ in range(rng.randrange(10))]
        text = ''.join(rng.choices('ab"\\/\n\t~ Я猫🌱', k=rng.randrange(30)))
        obj = {'n': n, 'a/b': values, 'name': text}
        line = json.dumps(obj, ensure_ascii=rng.choice([True, False]), separators=(',', ':'))
        inputs.extend([line, line[:rng.randrange(len(line))]])
        expected.extend([f'true {n} {len(values)}', text, 'false'])
    src = r'''import std.io;
import std.json;
fn main() {
    for i in 0..COUNT {
        let line = io.read_line(4096);
        let doc = json.parse(line);
        if doc.ok() {
            println(doc.ok(), doc.integer("/n", 0), doc.length("/a~1b"));
            let value = doc.text("/name", "invalid");
            println(json.quote(value));
        } else {
            println(doc.ok());
        }
    }
}
'''.replace('COUNT', str(len(inputs)))
    return src, ('\n'.join(inputs) + '\n').encode(), expected


def native(qedc, root, name, data):
    src, stdin, expected = data
    entry = root / f'{name}.qed'
    entry.write_text(src, encoding='utf-8')
    binary = root / (name + EXE)
    for flags in MODES:
        report(run([qedc, 'build', entry, *flags, '--json', '-o', binary]))
        result = run([binary], stdin)
        lines = result.stdout.decode().splitlines()
        if len(lines) != len(expected):
            raise AssertionError(f'{name} {flags}: expected {len(expected)} lines, got {len(lines)}')
        for i, (got, want) in enumerate(zip(lines, expected)):
            if name == 'documents' and i % 3 == 1:
                got = json.loads(got)
            if got != want:
                raise AssertionError(f'{name} {flags} line {i+1}: expected {want!r}, got {got!r}\n{src}')
    print(f'{name}: {len(expected)} checked values x {len(MODES)} modes')


def runtime_errors(qedc, root):
    entry = root / 'traps.qed'
    binary = root / ('traps' + EXE)
    entry.write_text('''import std.io;
import std.str as text;
import std.vec { new_vec };

fn main() -> int {
    let line = io.read_line(32);
    let op = text.to_int(line);
    let arg = text.to_int(io.read_line(32));
    if op == 0 { println(99 / arg); }
    if op == 1 { println(17 % arg); }
    if op == 2 { let a = [5, 9, 4]; println(a[arg]); }
    if op == 3 { let a = [5, 9, 4]; a[arg] = 3; println(a[0]); }
    if op == 4 { let b = make u8[arg]; println(b.len); }
    if op == 5 { let v = new_vec<int>(); v.push(8); println(v.get(arg * arg)); }
    if op == 6 { println((9 as u8) / (arg as u8)); }
    if op == 7 { let v = new int[arg]; println("allocated"); }
    println("done");
    return 0;
}
''', encoding='utf-8')
    # Each operation has both an invalid input and a successful neighbour.
    cases = [
        (0, 'division by zero', 3, '33'),
        (0, 'division by zero', 4, '1'),
        (-1, 'array index out of bounds', 0, '5'),
        (3, 'array index out of bounds', 0, '3'),
        (-1, 'negative allocation length', 0, '0'),
        (1, 'precondition', 0, '8'),
        (256, 'division by zero', 3, '3'),
        (-1, 'negative allocation length', 0, 'allocated'),
    ]
    for flags in MODES:
        report(run([qedc, 'build', entry, *flags, '--json', '-o', binary]))
        for i, (bad, reason, good, answer) in enumerate(cases):
            failure = run([binary], f'{i}\n{bad}\n'.encode(), codes=(1,))
            output, message = failure.stdout.decode(), failure.stderr.decode()
            if 'RUNTIME CONTRACT VIOLATION' not in message or reason not in message or 'RUNTIME' in output or 'done' in output:
                raise AssertionError(f'{flags} case {i}: {output!r} {message!r}')
            output = run([binary], f'{i}\n{good}\n'.encode()).stdout.decode()
            if output.splitlines() != [answer, 'done']:
                raise AssertionError(f'{flags} case {i}: {output!r}')
    print(f'Runtime: {len(cases)} expected traps and {len(cases)} successes x {len(MODES)} modes')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target' / 'release' / ('qedc' + EXE))
    parser.add_argument('--seed', type=int, default=42)
    parser.add_argument('--cases', type=int, default=256)
    args = parser.parse_args()
    if args.cases < 1 or not args.qedc.is_file():
        parser.error('provide a built --qedc and a positive --cases count')
    qedc = args.qedc.resolve()
    print(f'seed={args.seed} cases={args.cases} compiler={qedc}', flush=True)
    with tempfile.TemporaryDirectory(prefix='qed-stability-') as directory:
        root = Path(directory)
        verify_mutations(qedc, root, args.cases, random.Random(args.seed))
        native(qedc, root, 'arithmetic', arithmetic(args.cases, random.Random(args.seed)))
        native(qedc, root, 'documents', documents(args.cases, random.Random(args.seed)))
        runtime_errors(qedc, root)


if __name__ == '__main__':
    main()
