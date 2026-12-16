#!/bin/sh
set -eu
set -o pipefail
# declassify-binary.sh DIR TRUSTED SRCDIR: every declassify site keeps its call in crypto's object code
# (docs/rca/2026-12-14-declassify-call-deleted.md). DIR is scripts/ct-binary.sh's split of the shipped build (DIR/syms:
# `ordinal TAB symbol`; DIR/fn/<ordinal>: one fn's normalised text, relocations included). The sites are TRUSTED.md's
# `| ct-declassify: <X>#<k>: ` rows, which scripts/declassify-gate.sh pins to the MIR report's sites. Each fn X holding
# sites carries #[inline(never)] in SRCDIR (scripts/ct-inline-lint.sh), so its sites sit in its own symbol: that symbol
# exists once and holds exactly as many calls to a crypto::ct::declassify instance as X has rows, and crypto's object code
# holds no other such call. CT-ASM's judge reads a declassify only at its call, so a missing call fails that root closed;
# this gate names the site instead. Prints `declassify-binary: N declassify sites, each with its call` on success.
[ $# -eq 3 ] || { echo "usage: declassify-binary.sh DIR TRUSTED SRCDIR" >&2; exit 1; }
d=$1 trusted=$2 src=$3
fail() { echo "declassify-binary: $*" >&2; exit 1; }
[ -s "$d/syms" ] && [ -d "$d/fn" ] || fail "no $d/syms or $d/fn"
[ -f "$trusted" ] || fail "no $trusted"
# A call inside the instance's own codegen unit relocates against its section symbol (`.text._RINvNtCs<h>_6crypto2ct10declassify<T>EB<n>_`,
# the v0 mangling of the same instance), not its name: which form appears depends on the unit partition.
call='^R_X86_64_(PLT32|PC32) (crypto::ct::declassify::<[^>]*>|\.text\._RINvNtCs[0-9A-Za-z]+_6crypto2ct10declassify[a-z]+EB[0-9a-z]*_)-0x4$'
fns=$(awk -F'|' '/^\| ct-declassify: / { k = $2; sub(/^ ct-declassify: /, "", k); sub(/#[0-9]+: .*/, "", k); print k }' "$trusted" | LC_ALL=C sort)
[ -n "$fns" ] || fail "no ct-declassify row in $trusted"
# shellcheck disable=SC2046 # the paths have no spaces
"$(dirname "$0")/ct-inline-lint.sh" "$src" $(printf '%s\n' "$fns" | LC_ALL=C uniq) \
    || fail "a fn holding a declassify site lacks #[inline(never)] (above): its sites could sit in its callers' symbols"
bad=0
for x in $(printf '%s\n' "$fns" | LC_ALL=C uniq); do
    want=$(printf '%s\n' "$fns" | grep -cxF "$x")
    k=$(awk -F'\t' -v s="$x" '$2 == s { print $1 }' "$d/syms")
    [ "$(printf '%s' "$k" | grep -c .)" -eq 1 ] || { echo "declassify-binary: $x is not one symbol in $d/syms" >&2; bad=1; continue; }
    got=$({ grep -cE "$call" "$d/fn/$k" || [ $? -eq 1 ]; })
    [ "$got" -eq "$want" ] || { echo "declassify-binary: $x has $want declassify sites but $got calls to crypto::ct::declassify in its object code" >&2; bad=1; }
done
[ "$bad" -eq 0 ] || fail "declassify sites without their call (above): a call the optimiser removed is a declassify CT-ASM cannot see"
n=$(printf '%s\n' "$fns" | grep -c .)
all=$(cat "$d"/fn/* | { grep -cE "$call" || [ $? -eq 1 ]; })
[ "$all" -eq "$n" ] || fail "$n declassify sites but $all calls to crypto::ct::declassify in crypto's object code"
echo "declassify-binary: $n declassify sites, each with its call"
