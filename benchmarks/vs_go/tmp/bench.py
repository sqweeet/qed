#!/usr/bin/env python3
"""Temporary: several compilers, Go and C on one runner in alternating rounds.

bench.py OUT.json RUN_ROUNDS BUILD_ROUNDS name=CHECKOUT ...   (each with target/release/qedc and std)
"""
import hashlib, json, os, shutil, statistics as st, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
VS = HERE.parent
ROOT = VS.parent.parent
sys.path.insert(0, str(VS))
import run as vs

OUT = vs.OUT
RESULT, ROUNDS, BUILDS = Path(sys.argv[1]).resolve(), int(sys.argv[2]), int(sys.argv[3])
TREES = {k: Path(v).resolve() for k, v in (a.split('=') for a in sys.argv[4:])}


def qedc(name):
    return str(TREES[name] / 'target/release/qedc')


def env(name, **more):
    return dict(os.environ, QED_STD_PATH=str(TREES[name] / 'std'), **more)


def summary(xs):
    m = st.median(xs)
    return {'median': m, 'mad': st.median(abs(x - m) for x in xs), 'min': min(xs), 'max': max(xs)}


def text_hash(exe):
    with tempfile.NamedTemporaryFile() as f:
        subprocess.run(['objcopy', '-O', 'binary', '--only-section=.text', exe, f.name], check=True)
        return hashlib.sha256(Path(f.name).read_bytes()).hexdigest()[:12]


def execute(exe):
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as report:
        subprocess.run(['sh', '-c', 'exec "$0" "$1" 3>&2 2>/dev/null', OUT / 'measure4', exe], cwd=OUT, stdout=out, stderr=report, check=True)
        report.seek(0)
        code, wall, cpu, memory = map(int, report.read().split())
        if code:
            sys.exit(f'{exe.name} ended with {code}')
        out.seek(0)
        return wall / 1000, cpu / 1000, memory / 1024, hashlib.sha256(out.read()).hexdigest()


def runtime():
    result = {}
    for name in sorted(p.stem for p in VS.glob('*.qed')):
        commands = {}
        for c in TREES:
            commands[c] = ([qedc(c), 'build', VS / f'{name}.qed', '-o'], [], env(c))
        commands['v04quick'] = ([qedc('v04'), 'build', '--quick', VS / f'{name}.qed', '-o'], [], env('v04'))
        commands['go'] = (['go', 'build', '-o'], [VS / f'{name}.go'], None)
        if (VS / f'{name}.c').exists():
            commands['c'] = (['cc', '-O3', VS / f'{name}.c', '-o'], ['-lm'], None)
        labels, case = [], {}
        for label, (head, tail, e) in commands.items():
            exe = OUT / f'{name}.{label}'
            exe.unlink(missing_ok=True)
            done = subprocess.run([*head, exe, *tail], env=e, capture_output=True, text=True)
            if done.returncode:
                print(f'{name}: {label} does not build it\n{(done.stdout + done.stderr)[:1500]}', flush=True)
                continue
            labels.append(label)
            case[label] = {'text': text_hash(exe), 'wall': [], 'cpu': [], 'mb': []}
        # A second copy of the same program shows the noise.
        if 'v04' in labels:
            shutil.copy(OUT / f'{name}.v04', OUT / f'{name}.v04copy')
            labels.append('v04copy')
            case['v04copy'] = {'text': case['v04']['text'], 'wall': [], 'cpu': [], 'mb': []}
        digests = {}
        for i in range(ROUNDS + 1):
            turn = i % len(labels)
            for label in labels[turn:] + labels[:turn]:
                wall, cpu, mb, digests[label] = execute(OUT / f'{name}.{label}')
                if i:
                    case[label]['wall'].append(wall), case[label]['cpu'].append(cpu), case[label]['mb'].append(mb)
        if len(set(digests.values())) != 1:
            sys.exit(f'{name}: the outputs differ: {digests}')
        print(f'\n{name:12}{"wall":>9}{"+-":>7}{"min":>9}{"max":>9}{"cpu":>10}{"+-":>7}{"MB":>8}  text')
        for label in labels:
            row = case[label]
            for k in ('wall', 'cpu', 'mb'):
                row[k] = summary(row[k])
            w, c = row['wall'], row['cpu']
            print(f'  {label:10}{w["median"]:9.1f}{w["mad"]:7.1f}{w["min"]:9.1f}{w["max"]:9.1f}{c["median"]:10.1f}{c["mad"]:7.1f}{row["mb"]["median"]:8.1f}  {row["text"]}', flush=True)
        result[name] = case
    for label in result['json']:
        rs = [c['go']['wall']['median'] / c[label]['wall']['median'] for c in result.values() if label in c]
        print(f'{label}: geometric mean {st.geometric_mean(rs):.2f}x the speed of Go in {len(rs)} programs')
    return result


class Project:
    """A copy of one program with a cache of its own, edited without a repeat."""

    def __init__(self, work, label, tool, std, source, folder, flags):
        self.label, self.tool, self.flags, self.n = label, tool, flags, 1000
        self.dir = work / label
        if folder:
            shutil.copytree(folder, self.dir)
            self.file = self.dir / source
        else:
            self.dir.mkdir()
            self.file = self.dir / f'main{Path(source).suffix}'
            shutil.copy(source, self.file)
        self.text = self.file.read_text()
        self.cache = work / f'{label}.cache'
        self.env = dict(os.environ)
        self.env['GOCACHE' if tool == 'go' else 'QED_CACHE_DIR'] = str(self.cache)
        if std:
            self.env['QED_STD_PATH'] = str(std)
        self.times = {s: [] for s in ('first', 'again', 'edit')}

    def edit(self):
        self.n += 1
        go, end = self.tool == 'go', '' if self.tool == 'go' else ';'
        main = next(m for m in ('func main() {', 'fn main() -> int {', 'fn main() {') if m in self.text)
        back = 'return 0' if 'int' in main else 'return'
        text = self.text.replace(main, f'{main}\n    if edited(0) == 7 {{ {back}{end} }}\n', 1)
        head = 'func edited(x int) int {' if go else 'fn edited(x: int) -> int {'
        self.file.write_text(f'{text}\n{head}\n    return x + {self.n}{end}\n}}\n')

    def build(self, state):
        out = self.dir / 'main.out'
        out.unlink(missing_ok=True)
        command = ['go', 'build', '-o', out, self.file] if self.tool == 'go' else [self.tool, 'build', self.file, '-o', out, *self.flags]
        start = time.perf_counter()
        done = subprocess.run(command, cwd=self.dir, env=self.env, capture_output=True, text=True)
        took = (time.perf_counter() - start) * 1000
        if done.returncode:
            sys.exit(f'{self.label}: {done.stdout}{done.stderr}')
        if state:
            self.times[state].append(took)


def builds():
    result = {}
    print(f'\nbuild ms{"":22}' + ''.join(f'{s:>16}' for s in ('first', 'again', 'edit')))
    for name in ('json', 'server', 'lines', 'map_str', 'sorting', 'strings', 'println'):
        with tempfile.TemporaryDirectory() as tmp:
            work, ps = Path(tmp), []
            for c in TREES:
                for quick in (False, True) if c == 'v04' else (False,):
                    label, flags = c + ('quick' if quick else ''), ['--quick'] if quick else []
                    if name != 'server':
                        ps.append(Project(work, label, qedc(c), TREES[c] / 'std', VS / f'{name}.qed', None, flags))
                    elif (TREES[c] / 'examples/server/main.qed').exists():
                        ps.append(Project(work, label, qedc(c), TREES[c] / 'std', 'main.qed', TREES[c] / 'examples/server', flags))
            if name == 'server':
                # The smaller server of 0.3 with the compiler of 0.4.
                ps.append(Project(work, 'v04of03', qedc('v04'), TREES['v04'] / 'std', 'main.qed', TREES['v03'] / 'examples/server', []))
            go = VS / f'{name}.go' if name != 'server' else ROOT / 'examples/server/bench/server.go'
            ps.append(Project(work, 'go', 'go', None, go, None, []))
            for i in range(BUILDS):
                turn = i % len(ps)
                for p in ps[turn:] + ps[:turn]:
                    # first: empty cache. again: no change. edit: one number.
                    shutil.rmtree(p.cache, ignore_errors=True)
                    p.edit()
                    p.build('first')
                    p.build('again')
                    p.edit()
                    p.build('edit')
            result[name] = {}
            for p in ps:
                row = {s: summary(t) for s, t in p.times.items() if t}
                result[name][p.label] = row
                print(f'{name:12}{p.label:18}' + ''.join(f'{r["median"]:9.0f} +-{r["mad"]:4.0f}' for r in row.values()), flush=True)
    return result


OUT.mkdir(parents=True, exist_ok=True)
vs.write_inputs()
subprocess.run(['cc', '-O2', HERE / 'measure.c', '-o', OUT / 'measure4'], check=True)
info = [f'{vs.cpu_name()}, {os.cpu_count()} CPUs, {vs.platform.platform()}', vs.version(['go', 'version']), vs.version(['cc', '--version'])]
info += [f'{k} {subprocess.run(["git", "log", "-1", "--format=%h %cs %s"], cwd=v, capture_output=True, text=True).stdout.strip()}' for k, v in TREES.items()]
print(*info, sep='\n', flush=True)
data = {'info': info, 'run': runtime()}
RESULT.write_text(json.dumps(data))
data['build'] = builds() if BUILDS else {}
RESULT.write_text(json.dumps(data, indent=1))
