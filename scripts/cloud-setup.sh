#!/bin/bash --posix
set -eu
set -o pipefail
# cloud-setup.sh: what a fresh cloud machine lacks and the gates need: the whole history (carryovers.sh and requirements.sh look
# up merged commits), GNU awk (ct-check.sh reads wrongly under mawk), valgrind (ct-leak.sh) and the pinned ShellCheck (lint-scripts.sh), which goes into
# ~/.local/bin from PyPI's wheel, held to the sha256 below. Does nothing where they are there; prepush.sh runs it first.
cd "$(dirname "$0")/.."
PATH=$HOME/.local/bin:$PATH
[ "$(git rev-parse --is-shallow-repository)" = false ] || git fetch -q --unshallow origin
case $(awk --version 2>&1 < /dev/null || true) in
    "GNU Awk"*) ;;
    *) { apt-get install -y -q gawk || { apt-get update -q && apt-get install -y -q gawk; }; } > /dev/null 2>&1 ||
        echo "cloud-setup: could not install gawk; ct-check.sh needs it" >&2 ;;
esac
command -v valgrind > /dev/null ||
    { apt-get install -y -q valgrind || { apt-get update -q && apt-get install -y -q valgrind; }; } > /dev/null 2>&1 ||
    echo "cloud-setup: could not install valgrind; ct-leak.sh needs it" >&2
pin=$(sed -n 's/^version //p' tools/shellcheck-pin.txt)
[ -n "$pin" ] || { echo "cloud-setup: no version line in tools/shellcheck-pin.txt" >&2; exit 1; }
if [ "$(shellcheck --version 2> /dev/null | sed -n 's/^version: //p')" != "$pin" ]; then
    d=$(mktemp -d)
    trap 'rm -rf "$d"' EXIT
    echo "shellcheck-py==$pin.1 --hash=sha256:1b274df81de5b000ff78db433e7328b87e52e3c38481c60f8e488c3095beef05" > "$d/req"
    python3 -I -m pip download -q --no-deps --only-binary :all: --require-hashes -d "$d" -r "$d/req"
    python3 -I -m zipfile -e "$d"/*.whl "$d/x"
    mkdir -p "$HOME/.local/bin"
    install -m 755 "$d/x/shellcheck_py-$pin.1.data/scripts/shellcheck" "$HOME/.local/bin/shellcheck"
fi
