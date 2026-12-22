#!/bin/bash --posix
set -eu
set -o pipefail
# taint-ratchet.sh ROOT: the counts of `exclude`, `public`, `length`, `fresh` and `verdict` lines in tools/ct-driver/taint.txt (reviewed
# claims the secret-reach check trusts) equal the pins in tools/ct-driver/taint-ratchet.txt. A count above its pin fails (a new
# claim is no review away: replace it with a check); a count below fails until the pin is lowered with it, so a fallen
# count cannot rise again unseen. Raising a pin is a pinned-file change the coordinator decides.
root=${1:?root}
t=$root/tools/ct-driver/taint.txt
p=$root/tools/ct-driver/taint-ratchet.txt
die() { echo "taint-ratchet: $*" >&2; exit 1; }
[ -f "$t" ] && [ -f "$p" ] || die "missing $t or $p"
for k in exclude public length fresh verdict; do
    n=$(grep -c "^$k " "$t" || true)
    pin=$(sed -n "s/^$k \([0-9][0-9]*\)$/\1/p" "$p")
    [ -n "$pin" ] || die "$p has no '$k <count>' line"
    [ "$n" -le "$pin" ] || die "$n $k lines in taint.txt, above the pin $pin (the count may only fall)"
    [ "$n" -ge "$pin" ] || die "$n $k lines in taint.txt, below the pin $pin: lower the pin to $n"
done
echo "taint-ratchet: ok ($(grep -c '^exclude ' "$t") exclude, $(grep -c '^public ' "$t") public, $(grep -c '^length ' "$t") length, $(grep -c '^fresh ' "$t") fresh, $(grep -c '^verdict ' "$t") verdict)"
