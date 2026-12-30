#!/usr/bin/env python3
"""Build times of QED and Go in the states a programmer meets.

    python3 benchmarks/vs_go/build.py json map_str --before OLD_QEDC --before-std OLD_STD

first     nothing is cached, not even the standard library
new       another program with the same imports was built before
again     nothing changed
edit      one number in the program changed since the last build

"quick" is `qedc build --quick`, which compiles like `qedc run`. Every edit is one that no build has seen. Times are medians in ms.
"""
import argparse
import os
import shutil
import statistics as stats
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
STATES = ['first', 'new', 'again', 'edit']


class Project:
    """A copy of one program with caches of its own."""

    def __init__(self, tool, name, tmp, std, flags=()):
        self.tool, self.dir, self.flags = tool, tmp, flags
        self.source = tmp / f'main.{"go" if tool == "go" else "qed"}'
        self.text = (HERE / f'{name}{self.source.suffix}').read_text()
        self.env = dict(os.environ)
        if std:
            self.env['QED_STD_PATH'] = str(std)
        self.edits = 0

    def write(self):
        """Adds a function with a new number and a call of it to main."""
        self.edits += 1
        n = 1000 + self.edits
        go = self.tool == 'go'
        head = 'func edited(x int) int {' if go else 'fn edited(x: int) -> int {'
        main = 'func main() {' if go else 'fn main() {'
        call = f'if edited(0) == 7 {{ return{"" if go else ";"} }}'
        if main not in self.text:
            sys.exit(f'{self.source}: no plain main')
        text = self.text.replace(main, f'{main}\n    {call}\n', 1)
        self.source.write_text(f'{text}\n{head}\n    return x + {n}{"" if go else ";"}\n}}\n')

    def cache(self, name):
        path = self.dir / name
        self.env['GOCACHE' if self.tool == 'go' else 'QED_CACHE_DIR'] = str(path)
        return path

    def build(self):
        out = self.dir / 'main.out'
        out.unlink(missing_ok=True)
        command = ['go', 'build', '-o', out, self.source] if self.tool == 'go' else [self.tool, 'build', self.source, '-o', out, *self.flags]
        start = time.perf_counter()
        done = subprocess.run(command, cwd=self.dir, env=self.env, capture_output=True, text=True)
        took = (time.perf_counter() - start) * 1000
        if done.returncode:
            sys.exit(done.stdout + done.stderr)
        return took


def measure(project, rounds, warm):
    times = {state: [] for state in STATES}
    for i in range(rounds):
        project.write()
        shutil.rmtree(project.cache('cold'), ignore_errors=True)
        times['first'].append(project.build())
        # An object may depend on the path of the cache, so the path stays.
        path = project.cache('warm')
        shutil.rmtree(path, ignore_errors=True)
        shutil.copytree(warm, path)
        times['new'].append(project.build())
        times['again'].append(project.build())
        project.write()
        times['edit'].append(project.build())
    return times


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('cases', nargs='*')
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target' / 'release' / 'qedc')
    parser.add_argument('--before', type=Path)
    parser.add_argument('--before-std', type=Path)
    parser.add_argument('--rounds', type=int, default=5)
    args = parser.parse_args()
    cases = args.cases or sorted(p.stem for p in HERE.glob('*.qed'))
    qedc = str(args.qedc.resolve())
    tools = [('build', qedc, None), ('quick', qedc, None), ('go', 'go', None)]
    if args.before:
        tools.insert(0, ('before', str(args.before.resolve()), args.before_std))
    print(f'{"":20}' + ''.join(f'{state:>9}' for state in STATES))
    with tempfile.TemporaryDirectory() as tmp:
        for name in cases:
            for label, tool, std in tools:
                work = Path(tmp) / f'{name}-{label}'
                work.mkdir()
                project = Project(tool, name, work, std, ['--quick'] if label == 'quick' else [])
                # Another program with the same imports fills the cache.
                project.write()
                warm = work / 'other'
                filled = project.cache('warm')
                project.build()
                filled.rename(warm)
                times = measure(project, args.rounds, warm)
                print(f'{name:12}{label:8}' + ''.join(f'{stats.median(times[s]):9.0f}' for s in STATES), flush=True)
                shutil.rmtree(work, ignore_errors=True)


if __name__ == '__main__':
    main()
