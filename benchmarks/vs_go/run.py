#!/usr/bin/env python3
"""Compare QED with Go, and with C where a C version exists.

    python3 benchmarks/vs_go/run.py
    python3 benchmarks/vs_go/run.py nbody trees --rounds 11 --before /path/to/old/qedc

Every program exists once per language with the same algorithm and input. The
outputs have to be equal byte by byte. Run time is the wall time of the whole
process, memory is its peak resident set. Rounds go through the languages in
turn, so a slow moment of the machine hits all of them. Compile time is a build
from scratch with a warm cache of the standard library, which both `qedc` and
`go build` keep. Results go to target/benchmarks/vs_go. Linux and macOS only.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics as stats
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUT = ROOT / 'target' / 'benchmarks' / 'vs_go'


def write_inputs():
    """Inputs too large for the repository. The same bytes on every machine."""
    x = 1

    def draw(n):
        nonlocal x
        x = x * 48271 % 2147483647
        return x % n

    if not (OUT / 'data.log').exists():
        levels = ['INFO', 'INFO', 'INFO', 'DEBUG', 'WARN', 'ERROR']
        with open(OUT / 'data.log', 'w', newline='\n') as f:
            for i in range(1_000_000):
                f.write(f'2026-01-{i % 28 + 1:02} user{draw(5000)} {levels[draw(6)]} {draw(100000)} /page/{draw(300)}\n')
    if not (OUT / 'data.json').exists():
        users = [{'id': i, 'name': f'User {draw(100000)} "x"', 'score': draw(1000000) / 1000,
                  'active': draw(2) == 1, 'tags': [f'tag{draw(50)}' for _ in range(draw(5))]}
                 for i in range(150_000)]
        (OUT / 'data.json').write_text(json.dumps({'users': users}, indent=0))


def cpu_name():
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name'):
                return line.split(':', 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def version(command):
    return subprocess.run(command, capture_output=True, text=True).stdout.splitlines()[0]


def build(command, exe, rounds, env):
    times = []
    for _ in range(rounds):
        exe.unlink(missing_ok=True)
        start = time.perf_counter()
        done = subprocess.run(command, cwd=OUT, env=env, capture_output=True, text=True)
        times.append((time.perf_counter() - start) * 1000)
        if done.returncode:
            sys.exit(f'{" ".join(map(str, command))}\n{done.stdout}{done.stderr}')
    return stats.median(times)


def run(exe):
    """Wall time in ms, peak memory in MB and a hash of the output."""
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as report:
        # The launcher writes to descriptor 3, which the shell opens on stderr.
        subprocess.run(['sh', '-c', 'exec "$0" "$1" 3>&2 2>/dev/null', OUT / 'measure', exe],
                       cwd=OUT, stdout=out, stderr=report, check=True)
        report.seek(0)
        code, wall, memory = map(int, report.read().split())
        if code:
            sys.exit(f'{exe.name} ended with {code}')
        out.seek(0)
        digest = hashlib.sha256(out.read()).hexdigest()
    unit = 1 << 20 if platform.system() == 'Darwin' else 1 << 10
    return wall / 1000, memory / unit, digest


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('cases', nargs='*', help='program names (default: all)')
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target' / 'release' / 'qedc')
    parser.add_argument('--before', type=Path, help='an older qedc to measure as well')
    parser.add_argument('--before-std', type=Path, help='the std directory of that compiler')
    parser.add_argument('--rounds', type=int, default=7)
    parser.add_argument('--builds', type=int, default=3)
    args = parser.parse_args()
    available = sorted(p.stem for p in HERE.glob('*.qed'))
    cases = args.cases or available
    if unknown := set(cases) - set(available):
        parser.error(f'unknown: {", ".join(unknown)}; available: {", ".join(available)}')
    if not shutil.which('go'):
        parser.error('go is not in PATH')
    OUT.mkdir(parents=True, exist_ok=True)
    write_inputs()
    subprocess.run(['cc', '-O2', HERE / 'measure.c', '-o', OUT / 'measure'], check=True)

    result = {'machine': f'{cpu_name()}, {os.cpu_count()} CPUs, {platform.platform()}',
              'go': version(['go', 'version']), 'cc': version(['cc', '--version']),
              'rounds': args.rounds, 'cases': {}}
    print(result['machine'], result['go'], result['cc'], sep='\n')

    for name in cases:
        commands = {}
        if args.before:
            env = dict(os.environ, QED_STD_PATH=str(args.before_std.resolve())) if args.before_std else None
            commands['before'] = ([args.before.resolve(), 'build', HERE / f'{name}.qed', '-o'], [], env)
        commands['qed'] = ([args.qedc.resolve(), 'build', HERE / f'{name}.qed', '-o'], [], None)
        commands['go'] = (['go', 'build', '-o'], [HERE / f'{name}.go'], None)
        if (HERE / f'{name}.c').exists():
            commands['c'] = (['cc', '-O3', HERE / f'{name}.c', '-o'], ['-lm'], None)
        case = {}
        for label, (head, tail, env) in commands.items():
            exe = OUT / f'{name}.{label}'
            compile_ms = build([*head, exe, *tail], exe, args.builds, env)
            case[label] = {'compile_ms': compile_ms, 'size_kb': exe.stat().st_size / 1024, 'ms': [], 'mb': []}
        digests = {}
        for index in range(args.rounds + 1):
            for label in commands:
                wall, memory, digests[label] = run(OUT / f'{name}.{label}')
                if index:  # the first round only warms up
                    case[label]['ms'].append(wall)
                    case[label]['mb'].append(memory)
        if len(set(digests.values())) != 1:
            sys.exit(f'{name}: the outputs differ')
        result['cases'][name] = case
        print(f'\n{name:12}{"ms":>9}{"+-":>7}{"MB":>8}{"KB":>8}{"build ms":>10}')
        for label, row in case.items():
            row['median_ms'] = stats.median(row['ms'])
            row['mad_ms'] = stats.median(abs(t - row['median_ms']) for t in row['ms'])
            row['median_mb'] = stats.median(row['mb'])
            print(f'  {label:10}{row["median_ms"]:9.1f}{row["mad_ms"]:7.1f}{row["median_mb"]:8.1f}'
                  f'{row["size_kb"]:8.0f}{row["compile_ms"]:10.0f}', flush=True)

    for label in ('before', 'qed', 'c'):
        ratios = [c['go']['median_ms'] / c[label]['median_ms'] for c in result['cases'].values() if label in c]
        if ratios:
            print(f'\n{label}: geometric mean {stats.geometric_mean(ratios):.2f}x the speed of Go in {len(ratios)} programs')
    (OUT / 'results.json').write_text(json.dumps(result, indent=1) + '\n')


if __name__ == '__main__':
    main()
