#!/usr/bin/env python3
"""Exchange files with the system gzip in both directions.

usage: check.py <gzip built from main.qed> [megabytes]
"""
import gzip
import os
import random
import subprocess
import sys
import tempfile

tool = os.path.abspath(sys.argv[1])
size = int(sys.argv[2]) * 1000000 if len(sys.argv) > 2 else 2000000
rng = random.Random(42)
here = os.path.dirname(os.path.abspath(__file__))
source = b"".join(open(os.path.join(here, n), "rb").read() for n in sorted(os.listdir(here)) if n.endswith(".qed"))
words = source.split()

samples = {
    "empty": b"",
    "byte": b"x",
    "source": source,
    "zeros": bytes(size),
    "noise": rng.randbytes(size),
    "words": b" ".join(rng.choice(words) for _ in range(size // 8)),
    "far": (lambda block: block * 40)(rng.randbytes(32768)),
    "numbers": "\n".join(str(i * i) for i in range(size // 12)).encode(),
}
for i in range(60):
    letters = rng.randint(1, 256)
    samples[f"random {i}"] = bytes(rng.randrange(letters) for _ in range(rng.randint(0, 5000)))


def run(*command, data=None):
    done = subprocess.run(command, input=data, capture_output=True)
    if done.returncode != 0:
        sys.exit(f"{command}: {done.returncode} {done.stderr.decode()}")
    return done.stdout


with tempfile.TemporaryDirectory() as folder:
    plain, packed, back = (os.path.join(folder, n) for n in ("plain", "packed.gz", "back"))
    for name, data in samples.items():
        open(plain, "wb").write(data)
        sizes = []
        for level in ("-1", "-6", "-9"):
            run(tool, level, plain, packed)
            assert run("gzip", "-dc", packed) == data, f"{name}: gzip cannot read level {level}"
            sizes.append(os.path.getsize(packed))
            theirs = run("gzip", "-c", level, data=data)
            open(packed, "wb").write(theirs)
            run(tool, "-d", packed, back)
            assert open(back, "rb").read() == data, f"{name}: cannot read gzip {level}"
        # A file name, a comment and two members.
        run("gzip", "-kfN", plain)
        joined = open(plain + ".gz", "rb").read() + gzip.compress(data)
        assert run(tool, "-d", "-", "-", data=joined) == data + data, f"{name}: two members"
        if not name.startswith("random"):
            print(f"{name}: {len(data)} -> {sizes}, gzip -9: {len(theirs)}")
    # Damaged files end with an error and never with a crash.
    good = bytearray(gzip.compress(source[:3000]))
    for _ in range(400):
        bad = bytearray(good[: rng.randint(0, len(good))] if rng.random() < 0.3 else good)
        for _ in range(rng.randint(1, 4)):
            if bad:
                bad[rng.randrange(len(bad))] = rng.randrange(256)
        done = subprocess.run([tool, "-d", "-", "-"], input=bytes(bad), capture_output=True)
        assert done.returncode in (0, 1), f"crash: {done.returncode} {done.stderr[-300:]}"
        assert done.returncode == 1 or bytes(bad)[10:] == bytes(good)[10:] or done.stdout == source[:3000], "damage"
print("ok")
