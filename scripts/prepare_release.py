#!/usr/bin/env python3
"""Turn the three CI archives for one commit into GitHub release assets."""

import hashlib
import re
from pathlib import Path

TEMPLATE = Path(__file__).with_name("install.sh")
MACOS = "qed-arm64-macos.tar.gz"
LINUX = "qed-x86_64-linux.tar.gz"
WINDOWS = "qed-x86_64-windows.zip"


def render(version, macos_sha, linux_sha):
    if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version):
        raise ValueError(f"Expected a stable version, got {version!r}")
    if not all(re.fullmatch(r"[a-f0-9]{64}", s) for s in (macos_sha, linux_sha)):
        raise ValueError("Invalid archive digest")
    return (TEMPLATE.read_text(encoding="utf-8")
            .replace("@VERSION@", version)
            .replace("@SHA256_MACOS@", macos_sha)
            .replace("@SHA256_LINUX@", linux_sha))


def main():
    from package import ROOT, package_version

    dist = ROOT / "dist"
    version = package_version()
    digests = {name: hashlib.sha256((dist / name).read_bytes()).hexdigest()
               for name in (MACOS, LINUX, WINDOWS)}
    installer = render(version, digests[MACOS], digests[LINUX]).encode()
    (dist / "install.sh").write_bytes(installer)
    digests["install.sh"] = hashlib.sha256(installer).hexdigest()
    checksums = "".join(f"{digest}  {name}\n" for name, digest in digests.items())
    (dist / "SHA256SUMS").write_bytes(checksums.encode("ascii"))
    print(f"Prepared QED v{version} in {dist}")
    print(checksums, end="")


if __name__ == "__main__":
    main()
