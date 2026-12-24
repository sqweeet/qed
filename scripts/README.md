# Publishing QED

Use the archives from one successful CI run on `main`. CI builds the native tools, packages the compiler with its standard library and tests the installation. The workflow has read-only repository access. Publishing is a separate maintainer action.

Linux CI runs the native test suite with the host toolchain and builds the release compiler with static musl. This keeps `qedc` independent of the build machine's glibc version. Compiled QED programs still use the host C toolchain.

From a clean checkout of the tested commit, set `RUN_ID` to its workflow run number shown in the Actions URL, then run

```sh
test "$(gh run view "$RUN_ID" --json headSha,conclusion --jq '.headSha + " " + .conclusion')" = "$(git rev-parse HEAD) success" || exit 1
gh run download "$RUN_ID" --pattern 'qed-*' --dir dist/ci
cp dist/ci/qed-*/* dist/
python3 -B scripts/prepare_release.py
(cd dist && shasum -a 256 -c SHA256SUMS)
```

Start with an empty `dist/`. Check that the tag matches `Cargo.toml`, inspect `dist/install.sh` and the checksums, and publish the five files together. For example, for version 0.2.0 use

```sh
gh release create v0.2.0 --target "$(git rev-parse HEAD)" --title 'QED v0.2.0' --generate-notes \
    dist/install.sh dist/SHA256SUMS dist/qed-arm64-macos.tar.gz dist/qed-x86_64-linux.tar.gz dist/qed-x86_64-windows.zip
```

Use a new version for each release. The released installer embeds that version and both Unix archive digests. The stable URL follows the latest GitHub release. The template in this directory cannot install a compiler on its own.

For a local test on macOS or Linux, run `cargo build --release`, `python3 scripts/package.py` and `python3 tests/install.py`. These tests use a temporary home and a local download stub.

## Optional short URL

On a domain you control, point the installer subdomain at an HTTPS redirect. For example, a Caddy site can serve

```caddyfile
get.example.com {
    redir / https://github.com/sqweeet/qed/releases/latest/download/install.sh 302
}
```

Replace the example hostname and verify the response with `curl -fsSL https://get.example.com/ -o installer.sh` followed by `cmp installer.sh dist/install.sh` before advertising the shorter address. Keep the root domain available for documentation.
