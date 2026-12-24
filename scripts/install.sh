#!/bin/sh
# Release template. Download the rendered install.sh from GitHub Releases.
# Keep the entire program in one block so a truncated pipe cannot install QED.
{
set -eu

fail() {
    printf 'qed: %s\n' "$*" >&2
    exit 1
}

setup_path() {
    case ":$PATH:" in
        *":$HOME/.qed/bin:"*) return ;;
    esac
    line='export PATH="$HOME/.qed/bin:$PATH"'
    profile=
    shell=${SHELL:-sh}
    case ${shell##*/} in
        zsh)  profile=${ZDOTDIR:-$HOME}/.zshrc ;;
        bash)
            profile=$HOME/.bashrc
            if [ "$os" = Darwin ]; then
                profile=$HOME/.bash_profile
                if [ ! -f "$profile" ]; then
                    if [ -f "$HOME/.bash_login" ]; then
                        profile=$HOME/.bash_login
                    elif [ -f "$HOME/.profile" ]; then
                        profile=$HOME/.profile
                    fi
                fi
            fi ;;
        sh|dash) profile=$HOME/.profile ;;
        fish) line='fish_add_path "$HOME/.qed/bin"' ;;
    esac
    if [ "$modify_path" = yes ] && [ -n "$profile" ]; then
        if ! grep -Fqx "$line" "$profile" 2>/dev/null; then
            if printf '\n# QED\n%s\n' "$line" >> "$profile"; then
                printf 'Added QED to %s\n' "$profile"
            else
                printf 'Could not update %s. Add the PATH entry manually.\n' "$profile" >&2
            fi
        fi
    fi
    printf 'To use qedc in this shell, run\n  %s\n' "$line"
}

install_qed() {
    modify_path=yes
    case "$#:${1-}" in
        0:) ;;
        1:--no-modify-path) modify_path=no ;;
        1:--help|1:-h) echo 'Usage: sh install.sh [--no-modify-path]'; return ;;
        *) fail 'Usage: sh install.sh [--no-modify-path]' ;;
    esac

    version='@VERSION@'
    os=$(uname -s)
    arch=$(uname -m)
    case "$os-$arch" in
        Darwin-arm64) target=arm64-macos; expected='@SHA256_MACOS@' ;;
        Linux-x86_64) target=x86_64-linux; expected='@SHA256_LINUX@' ;;
        *) fail "No shell installer for $os $arch. See https://github.com/sqweeet/qed/releases" ;;
    esac
    [ "${#expected}" = 64 ] || fail 'Use the install.sh asset from GitHub Releases.'
    case ${HOME-} in /*) ;; *) fail 'Set HOME to an absolute path.' ;; esac
    command -v curl >/dev/null || fail 'Install curl first.'
    command -v tar >/dev/null || fail 'Install tar first.'
    if command -v sha256sum >/dev/null; then
        sha256() { sha256sum; }
    elif command -v shasum >/dev/null; then
        sha256() { shasum -a 256; }
    else
        fail 'Install sha256sum or shasum first.'
    fi

    root=$HOME/.qed
    link=$root/bin/qedc
    name=$version-$target
    dest=$root/versions/$name
    umask 077
    mkdir -p "$root/bin" "$root/versions"
    if [ -L "$link" ]; then
        case $(readlink "$link") in
            ../versions/*/qedc) ;;
            *) fail "Refusing to replace an unrelated symlink at $link" ;;
        esac
    elif [ -e "$link" ]; then
        fail "Refusing to replace an existing file at $link"
    fi

    tmp=$(mktemp -d "$root/.install.XXXXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    trap 'exit 1' HUP INT TERM
    url="https://github.com/sqweeet/qed/releases/download/v$version/qed-$target.tar.gz"
    printf 'Downloading QED %s for %s...\n' "$version" "$target"
    curl -q --proto '=https' --tlsv1.2 -fsSL --retry 3 --connect-timeout 15 --max-time 180 \
        -o "$tmp/package.tar.gz" "$url" || fail 'Download failed.'
    actual=$(sha256 < "$tmp/package.tar.gz")
    [ "${actual%% *}" = "$expected" ] || fail 'SHA-256 mismatch. Aborting installation.'

    mkdir "$tmp/package"
    tar -xzf "$tmp/package.tar.gz" -C "$tmp/package"
    (
        cd "$tmp"
        unset QED_STD_PATH
        [ -f package/std/math.qed ] || fail 'Incomplete standard library.'
        [ "$(./package/qedc --version)" = "qedc $version" ] || fail 'Cannot run this compiler.'
        # Isolate the check from any project manifest above the user's home.
        printf '[package]\nname = "install_check"\nentry = "check.qed"\n' > qed.toml
        echo 'import std.math as m; fn main() { println(m.min_i(1, 2)); }' > check.qed
        ./package/qedc verify check.qed --strict >/dev/null || fail 'Cannot load the standard library.'
    )

    # Keep the active compiler intact until both the archive and std pass validation.
    mkdir "$root/.switch" 2>/dev/null || fail "Could not lock $root/.switch. Check for another installer."
    trap 'rmdir "$root/.switch"; rm -rf "$tmp"' EXIT
    if [ -e "$dest" ] || [ -L "$dest" ]; then
        if [ -L "$dest" ] || [ ! -x "$dest/qedc" ] || ! diff -qr "$dest" "$tmp/package" >/dev/null; then
            fail "Existing installation differs. Move $dest aside before reinstalling."
        fi
    else
        mv "$tmp/package" "$dest"
    fi
    ln -s "../versions/$name/qedc" "$tmp/qedc"
    mv -f "$tmp/qedc" "$link"
    printf 'Installed qedc %s at %s\n' "$version" "$link"
    setup_path
}

install_qed "$@"
}
