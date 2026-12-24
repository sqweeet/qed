#!/usr/bin/env python3
"""Package a native QED compiler after cargo build --release."""

import gzip
import os
import platform
import re
import subprocess
import tarfile
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    ("Darwin", "arm64"): "arm64-macos",
    ("Darwin", "aarch64"): "arm64-macos",
    ("Linux", "x86_64"): "x86_64-linux",
    ("Linux", "amd64"): "x86_64-linux",
    ("Windows", "amd64"): "x86_64-windows",
    ("Windows", "x86_64"): "x86_64-windows",
}


def package_version():
    # Python 3.9 has no tomllib. Read the literal version in [package] only.
    in_package = False
    for line in (ROOT / "Cargo.toml").read_text(encoding="utf-8").splitlines():
        line = line.partition("#")[0].strip()
        if line.startswith("["):
            in_package = line == "[package]"
        elif in_package:
            match = re.fullmatch(r"""version\s*=\s*["']([^"']+)["']""", line)
            if match:
                return match.group(1)
    raise SystemExit("Missing [package] version in Cargo.toml")


def write_tar(path, files):
    with path.open("wb") as stream, gzip.GzipFile(fileobj=stream, mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w") as archive:
            for name, source in files:
                entry = tarfile.TarInfo(name)
                entry.size = source.stat().st_size
                entry.mode = 0o755 if name == "qedc" else 0o644
                with source.open("rb") as data:
                    archive.addfile(entry, data)


def main():
    host = platform.system(), platform.machine().lower()
    target = TARGETS.get(host)
    if not target:
        raise SystemExit(f"Unsupported host: {host[0]} {host[1]}")
    windows = host[0] == "Windows"
    compiler = ROOT / "target" / "release" / ("qedc.exe" if windows else "qedc")
    modules = sorted(p for p in (ROOT / "std").glob("*.qed") if not p.name.startswith("."))
    if not modules or (ROOT / "std").is_symlink():
        raise SystemExit("Missing or invalid std directory")
    files = [(compiler.name, compiler), ("LICENSE", ROOT / "LICENSE")]
    files.extend((f"std/{p.name}", p) for p in modules)
    for _, source in files:
        if source.is_symlink() or not source.is_file():
            raise SystemExit(f"Expected a regular file: {source}")
    if not windows and not os.access(compiler, os.X_OK):
        raise SystemExit(f"Compiler is not executable: {compiler}")
    expected = f"qedc {package_version()}"
    actual = subprocess.check_output([compiler, "--version"], text=True, timeout=10).strip()
    if actual != expected:
        raise SystemExit(f"Expected {expected!r}, got {actual!r}")

    dist = ROOT / "dist"
    dist.mkdir(exist_ok=True)
    output = dist / f"qed-{target}.{'zip' if windows else 'tar.gz'}"
    with tempfile.TemporaryDirectory(dir=dist) as temp:
        path = Path(temp) / output.name
        if windows:
            with zipfile.ZipFile(path, "w") as archive:
                for name, source in files:
                    archive.writestr(zipfile.ZipInfo(name), source.read_bytes(), zipfile.ZIP_DEFLATED)
        else:
            write_tar(path, files)
        path.replace(output)
    print(output.relative_to(ROOT))


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.SubprocessError) as error:
        raise SystemExit(f"Packaging failed: {error}") from error
