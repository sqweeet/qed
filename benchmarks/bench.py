#!/usr/bin/env python3
"""Compare two release compilers on small QED programs.

    python3 benchmarks/bench.py --before /path/to/old/qedc --check-both-no-opt
    python3 benchmarks/bench.py rows stores --before /path/to/old/qedc --rounds 12

Times include process startup. Builds, linking and warm-ups are excluded.
All outputs are compared to the baseline compiler with --no-opt.
Generated files and the JSON report go to target/benchmarks by default.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import platform
import random
import statistics as stats
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BIN = ROOT / 'target' / 'benchmarks'
EXT = '.exe' if platform.system() == 'Windows' else ''
LABELS = ['before', 'after']


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_program(compiler, source, label, unoptimized=False):
    exe = BIN / f'{source.stem}.{label}{EXT}'
    args = [compiler, 'build', source, '-o', exe, '--emit-asm', str(exe) + '.s']
    if unoptimized:
        args.append('--no-opt')
    proc = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=45)
    if proc.returncode:
        raise SystemExit(proc.stdout.decode('utf-8', 'replace'))
    return exe


def run(exe, expected=None):
    t0 = time.perf_counter_ns()
    out = subprocess.check_output([exe], cwd=HERE, timeout=15)
    elapsed = (time.perf_counter_ns() - t0) / 1_000_000
    if expected is not None and out != expected:
        raise SystemExit(f'{exe.name}: expected {expected!r}, got {out!r}')
    return out, elapsed


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('cases', nargs='*', help='Workload names without .qed (default all)')
    parser.add_argument('--before', type=Path, required=True)
    parser.add_argument('--after', type=Path, default=ROOT / 'target' / 'release' / ('qedc' + EXT))
    parser.add_argument('--out', type=Path, default=BIN / 'results.json')
    parser.add_argument('--rounds', type=int, default=10)
    parser.add_argument('--warmups', type=int, default=2)
    parser.add_argument('--check-both-no-opt', action='store_true')
    args = parser.parse_args()
    for compiler in (args.before, args.after):
        if not compiler.is_file():
            parser.error(f'compiler not found: {compiler}')
    if args.rounds < 1 or args.warmups < 1:
        parser.error('rounds and warmups must be positive')
    sources = {p.stem: p for p in sorted(HERE.glob('*.qed'))}
    cases = args.cases or list(sources)
    if not set(cases).issubset(sources):
        parser.error('available cases: ' + ', '.join(sources))
    BIN.mkdir(exist_ok=True)
    compilers = {'before': args.before.resolve(), 'after': args.after.resolve()}
    result = {
        'platform': platform.platform(),
        'rounds': args.rounds, 'warmups': args.warmups,
        'time_unit': 'ms', 'timer': 'process wall time after warmup',
        'reference': 'before --no-opt',
        'checked_after_no_opt': args.check_both_no_opt,
        'compilers': {k: {'path': str(p), 'sha256': sha256(p)} for k,p in compilers.items()},
        'cases': {},
    }
    executables = {}
    expected = {}
    for name in cases:
        source = sources[name]
        ref = compile_program(compilers['before'], source, 'reference', True)
        expected[name], _ = run(ref)
        if args.check_both_no_opt:
            run(compile_program(compilers['after'], source, 'reference_after', True), expected[name])
        result['cases'][name] = {
            'source_sha256': sha256(source),
            'stdout': expected[name].decode('utf-8').strip(),
            'samples': {label: [] for label in LABELS},
        }
        for label, compiler in compilers.items():
            executables[name, label] = compile_program(compiler, source, label)
        hashes = {k: sha256(BIN / f'{name}.{k}{EXT}.s') for k in LABELS}
        result['cases'][name]['asm_sha256'] = hashes
        result['cases'][name]['same_asm'] = len(set(hashes.values())) == 1
        for warmup in range(args.warmups):
            for label in LABELS[::(-1 if warmup % 2 else 1)]:
                run(executables[name, label], expected[name])
        print(f'{name:10} OK {result["cases"][name]["stdout"]}', flush=True)
    rng = random.Random(1337)
    for idx in range(args.rounds):
        order = list(cases)
        rng.shuffle(order)
        for name in order:
            # Alternate A/B and B/A for each case independently of shuffled case order.
            for label in (LABELS if idx % 2 == 0 else reversed(LABELS)):
                _, elapsed = run(executables[name, label], expected[name])
                result['cases'][name]['samples'][label].append(elapsed)
    print(f'{"case":12} {"before ms":>10} {"after ms":>10} {"time diff":>10} {"speedup":>10}')
    for name, row in result['cases'].items():
        row['median'] = {label: stats.median(xs) for label, xs in row['samples'].items()}
        row['mad'] = {label: stats.median(abs(t - row['median'][label]) for t in xs)
                      for label, xs in row['samples'].items()}
        old, new = (row['median'][k] for k in LABELS)
        row['time_delta_pct'] = (new / old - 1) * 100
        row['speedup'] = old / new
        suffix = '  identical asm' if row['same_asm'] else ''
        print(f'{name:12} {old:10.3f} {new:10.3f} {row["time_delta_pct"]:+9.2f}% {row["speedup"]:9.3f}x{suffix}')
    ratio = math.exp(stats.mean(math.log(row['speedup']) for row in result['cases'].values()))
    result['geomean_speedup'] = ratio
    args.out.write_text(json.dumps(result, indent=2) + '\n')
    print(f'Geometric mean speedup {ratio:.3f}x')
    print(args.out)

if __name__ == '__main__':
    main()
