#!/bin/bash --posix
set -eu
set -o pipefail
# rfcq-shadow.sh: the rfc-quantity VIR resolver in shadow mode (9b4 Task 3; Task 4 deletes this and tools/rfcq_shadow.py
# when tools/rfc_quantity.py switches to VIR). NOT a gate. Logs the VIR of quic, quictls, h3 and tls
# (`cargo verus focus -- --no-verify --log vir`, about 10 s each warm, 1.3 GB peak) into target/vir/<crate>/crate.vir,
# one at a time and niced, then runs tools/rfcq_shadow.py: per root of tools/rfc-quantity-allow.txt, the item set 9b2's
# text resolver hashes (tools/rfc_quantity.py at the phase-9b2 commit PIN in tools/rfcq_shadow.py) against tools/vir.py's;
# every difference must be explained in tools/gate-demos/vir/diff-explained.txt.
root=$(cd "$(dirname "$0")/.." && pwd)
verus_ver=$(sed -n 's/^version //p' "$root/tools/verus-pin.txt")
[ -n "$verus_ver" ] || { echo "rfcq-shadow: no version line in tools/verus-pin.txt" >&2; exit 1; }
VERUS_HOME="${VERUS_HOME:-$HOME/.local/opt/verus/$verus_ver/verus-x86-linux}"
PATH="$VERUS_HOME:$PATH"
cd "$root"
tdir=$(cargo metadata --no-deps --format-version 1 | python3 -I -c 'import json, sys; print(json.load(sys.stdin)["target_directory"])')
for c in quic quictls h3 tls; do
    d=$root/target/vir/$c
    rm -rf "$d"
    mkdir -p "$d"
    # cargo does not fingerprint verus args: a cached crate would write no log; Verus clears --log-dir, so its output goes beside it
    cargo clean -q -p "$c" --target-dir "$tdir/verus-partial"
    t=$(date +%s)
    vf=$("$root/scripts/verus-features.sh" "$c") || exit 1
    # shellcheck disable=SC2086 # $vf is a word list
    (cd "crates/$c" && nice cargo verus focus $vf -- --no-verify --log vir --log-dir "$d") > "$d.out" 2>&1 || { cat "$d.out" >&2; echo "rfcq-shadow: verus --log vir on $c failed" >&2; exit 1; }
    [ -s "$d/crate.vir" ] || { echo "rfcq-shadow: no $d/crate.vir written" >&2; exit 1; }
    echo "rfcq-shadow: logged $c ($(($(date +%s) - t)) s, $(wc -c < "$d/crate.vir") bytes)"
done
nice python3 -I "$root/tools/rfcq_shadow.py" "$@"
