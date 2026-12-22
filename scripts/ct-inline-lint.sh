#!/bin/bash --posix
set -eu
set -o pipefail
# ct-inline-lint.sh SRCDIR PATH..: each PATH (crypto::<mod>::<fn>) is defined exactly once in SRCDIR/<mod>.rs and
# carries #[inline(never)] among the attribute lines right above its `fn` line. scripts/ct-binary.sh runs it on the
# fns its structural checks name: their out-of-line shape must come from the source, not from how rustc happened to
# partition codegen units (docs/rca/2026-11-16-ct-binary-codegen-units.md). Fails closed: no PATH is a failure.
[ $# -ge 2 ] || { echo "usage: ct-inline-lint.sh SRCDIR PATH.." >&2; exit 1; }
src=$1
shift
bad=0
for p in "$@"; do
    m=$(printf '%s' "$p" | sed -nE 's/^crypto::([a-z0-9_]+)::([A-Za-z0-9_]+)$/\1/p')
    f=$(printf '%s' "$p" | sed -nE 's/^crypto::([a-z0-9_]+)::([A-Za-z0-9_]+)$/\2/p')
    [ -n "$m" ] && [ -n "$f" ] || { echo "ct-inline-lint: $p is not crypto::<mod>::<fn>" >&2; bad=1; continue; }
    [ -f "$src/$m.rs" ] || { echo "ct-inline-lint: no $src/$m.rs for $p" >&2; bad=1; continue; }
    r=$(awk -v f="$f" '
        $0 ~ "^[[:space:]]*(pub(\\([a-z]+\\))?[[:space:]]+)?fn[[:space:]]+" f "[[:space:]]*[(<]" {
            n++; ok = 0
            for (i = NR - 1; i in a && a[i] ~ /^[[:space:]]*#\[/; i--) if (a[i] ~ /^[[:space:]]*#\[inline\(never\)\][[:space:]]*$/) ok = 1
            if (ok) good++
        }
        { a[NR] = $0 }
        END { print n + 0, good + 0 }' "$src/$m.rs")
    case $r in
        "1 1") ;;
        "1 0") echo "ct-inline-lint: $p has no #[inline(never)] right above its fn line ($src/$m.rs)" >&2; bad=1 ;;
        *) echo "ct-inline-lint: $p is defined ${r%% *} times in $src/$m.rs, want 1" >&2; bad=1 ;;
    esac
done
exit "$bad"
