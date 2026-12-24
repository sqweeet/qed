#!/usr/bin/env python3
"""Exercise the POSIX installer offline after scripts/package.py."""

import hashlib
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "scripts"))
from prepare_release import render


FAKE_CURL = """#!/usr/bin/env python3
import os, sys
from pathlib import Path

args = sys.argv[1:]
if [a for a in args if '://' in a] != [os.environ['TEST_URL']] or args.count('-o') != 1:
    sys.exit('unexpected curl arguments: ' + repr(args))
dest = Path(args[args.index('-o') + 1])
data = Path(os.environ['TEST_ARCHIVE']).read_bytes()
Path(os.environ['TEST_REQUEST']).touch()
if os.environ['TEST_PARTIAL'] == '1':
    dest.write_bytes(data[:256])
    sys.exit(18)
dest.write_bytes(data)
"""


def main():
    targets = {("Darwin", "arm64"): "arm64-macos", ("Linux", "x86_64"): "x86_64-linux"}
    target = targets[platform.system(), platform.machine().lower()]
    archive = ROOT / "dist" / f"qed-{target}.tar.gz"
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    compiler = ROOT / "target/release/qedc"
    name, version = subprocess.check_output([compiler, "--version"], text=True, timeout=10).split()
    assert name == "qedc"

    with tempfile.TemporaryDirectory(prefix="qed install ") as tmp:
        work = Path(tmp).resolve()
        curl = work / "curl"
        curl.write_text(FAKE_CURL)
        curl.chmod(0o755)
        request = work / "requested"
        env = {k: v for k, v in os.environ.items() if not k.startswith("QED_")}
        for key in ("ZDOTDIR", "ENV", "BASH_ENV", "CDPATH"):
            env.pop(key, None)
        env.update(SHELL="/bin/zsh", PATH=f"{work}:{env['PATH']}", TMPDIR=str(work),
                   TEST_ARCHIVE=str(archive), TEST_REQUEST=str(request),
                   TEST_URL=f"https://github.com/sqweeet/qed/releases/download/v{version}/{archive.name}")

        def install(home, *args, sha=digest, partial=False, foreign=False):
            home.mkdir(exist_ok=True)
            env.update(HOME=str(home), TEST_PARTIAL=str(int(partial)))
            request.unlink(missing_ok=True)
            proc = subprocess.run(["/bin/sh", "-s", "--", *args], input=render(version, sha, sha),
                                  cwd=work, env=env, text=True, capture_output=True, timeout=45)
            success = not (partial or foreign or sha != digest)
            assert proc.returncode >= 0 and (proc.returncode == 0) == success, proc
            if not foreign:
                assert request.exists(), "expected a download from the versioned release URL"
            assert not list((home / ".qed").glob(".install.*")), "installer left temporary files"

        home = work / "test home"
        exe = home / ".qed/bin/qedc"
        rc = home / ".zshrc"
        install(home)
        assert exe.is_file()
        initial = rc.read_bytes()
        path = subprocess.check_output(["/bin/sh", "-c", '. "$HOME/.zshrc"; command -v qedc'],
                                      cwd=work, env=env, text=True, timeout=10)
        assert path.strip() == str(exe), path
        install(home)
        assert rc.read_bytes() == initial, "reinstall duplicated shell setup"

        installed = exe.resolve()
        assert installed.is_relative_to(home)
        source = work / "main.qed"
        source.write_text("import std.math; fn main() { println(math.max_i(1, 42)); }\n")

        def check_installed():
            assert exe.resolve() == installed and rc.read_bytes() == initial
            assert exe.read_bytes() == compiler.read_bytes()
            assert (installed.parent / "std/math.qed").read_bytes() == (ROOT / "std/math.qed").read_bytes()
            out = subprocess.check_output([exe, "run", source, "--strict"], cwd=work, env=env,
                                          text=True, timeout=30)
            assert out == "42\n", out

        check_installed()
        install(home, sha="0" * 64)
        check_installed()
        install(home, partial=True)
        check_installed()

        quiet = work / "untouched profile"
        install(quiet, "--no-modify-path")
        assert (quiet / ".qed/bin/qedc").is_file()
        assert not any((quiet / f).exists() for f in (".zshrc", ".profile", ".bashrc"))

        other = work / "foreign home"
        foreign = other / ".qed/bin/qedc"
        foreign.parent.mkdir(parents=True)
        foreign.write_bytes(b"unmanaged file")
        install(other, foreign=True)
        assert not foreign.is_symlink() and foreign.read_bytes() == b"unmanaged file"
    print(f"Offline installation checks passed for {target}")


if __name__ == "__main__":
    main()
