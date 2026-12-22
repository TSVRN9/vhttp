#!/bin/bash --posix
set -eu
set -o pipefail
# token-gate.sh [ROOT]: a proof token out of nothing (`assume_new`), and an implementation of the runtime's boundary
# (`rt::sys::Wrap`), only in the static executable's own two files (docs/x86/runtime.md §6 lists what they stand for). Tests
# (crates/*/tests, and a `#[cfg(test)]` item up to the line that starts with its closing brace) may. Kept from the old escape gate: crates/textgate does not decide it yet.
root=${1:-$(cd "$(dirname "$0")/.." && pwd)}
fail() { echo "token-gate: $*" >&2; exit 1; }
files=$(find "$root"/crates/*/src -name '*.rs' ! -path "$root/crates/rt/src/main.rs" ! -path "$root/crates/rt/src/glue.rs") || fail "find failed"
[ -n "$files" ] || fail "no source under $root/crates"
bad=$(printf '%s\n' "$files" | tr '\n' '\0' | xargs -0 awk '
    FNR == 1 { t = 0 }
    /^#\[cfg\(test\)\]$/ { t = 1 }
    !t && (/(Tracked|Ghost)[ \t]*(::[ \t]*<.*>[ \t]*)?::[ \t]*assume_new[ \t]*\(/ || /(^|[^A-Za-z0-9_])Wrap[ \t]+for([^A-Za-z0-9_]|$)/) { print FILENAME ":" FNR ":" $0 }
    /^}/ { t = 0 }') || fail "awk failed"
[ -z "$bad" ] || fail "proof token or boundary outside the executable:
$bad"
