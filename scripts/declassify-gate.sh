#!/bin/bash --posix
set -eu
set -o pipefail
# declassify-gate.sh ROOT REPORT GATEDIR: the declassify gate of verify.sh, runnable alone
# (scripts/gate-demos.sh feeds it a temp tree). REPORT is ct-check's crypto report; ROOT holds
# TRUSTED.md; GATEDIR gets the sorted lists. The report's `declassify <path> bb<k>` lines (proved by
# report_sound to be every declassify call site the roots reach, once each: CTMIR-A2) and the TRUSTED.md
# `| ct-declassify: <path> bb<k>: ... | <file>:<line> |` rows must be the same list, one to one, and each
# row's source position must be the one the report's `site <path> bb<k> <file>:<line>` line gives.
# No source grep: the proof, not a text match, says which calls exist.
# Prints `declassify-gate: N declassify sites accounted` on success.
[ $# -eq 3 ] || { echo "usage: declassify-gate.sh ROOT REPORT GATEDIR" >&2; exit 1; }
root=$1 report=$2 g=$3
fail() { echo "declassify-gate: $*" >&2; exit 1; }
[ -f "$root/TRUSTED.md" ] || fail "no $root/TRUSTED.md"
cd "$root"
[ -f "$report" ] || fail "no $report"
[ -s "$report" ] || fail "$report is empty"
# The fe_from_be/sec1_decode_exec ct-declassify rows rely on these fns having no secret param.
for f in fe_from_be sec1_decode_exec; do
    grep -q "^checked crypto::p256::$f secret= ret=" "$report" || fail "crypto::p256::$f has a secret-labelled param (its ct-declassify row says none)"
done
# The exact secret set also pins n and bits public: modulus_bits runs on the public n in the allocating wrapper
# (rsa_pss_sign_inner, outside every root's closure since CTASM-R17), and the root takes its result as `bits`.
grep -q '^checked crypto::rsa::rsa_pss_sign_inner_into secret=d,msg,salt,out ret=' "$report" || fail "rsa_pss_sign_inner lost its secret labels"
grep -q '^checked crypto::rsa::mod_pow_ct secret=[^ ]*\be\b' "$report" || fail "mod_pow_ct's exponent is not secret"
mkdir -p "$g"
awk '$1 == "declassify" && NF == 3 && $3 ~ /^bb[0-9]+$/ { print $2, $3 }' "$report" | LC_ALL=C sort > "$g/report"
n=$(grep -c '^declassify ' "$report" || true)
[ "$n" -eq "$(wc -l < "$g/report" | tr -d ' ')" ] || fail "a declassify line of $report is not \`declassify <path> bb<k>\`"
awk '$1 == "site" && NF == 4 { print $2, $3, $4 }' "$report" | LC_ALL=C sort -u > "$g/report-sites"
awk -F'|' '/^\| ct-declassify: / { k = $2; sub(/^ ct-declassify: /, "", k); sub(/: .*/, "", k); s = $3; gsub(/^ +| +$/, "", s); print k, s }' TRUSTED.md | LC_ALL=C sort > "$g/trusted-sites"
awk '{ print $1, $2 }' "$g/trusted-sites" > "$g/trusted"
d=$(wc -l < "$g/report" | tr -d ' ')
[ "$d" -gt 0 ] || fail "no declassify site in $report"
while read -r k; do
    grep -qF "| ct-declassify: $k: " TRUSTED.md || fail "$k has no TRUSTED.md ct-declassify row"
done < "$g/report"
n=$(grep -c '^| ct-declassify: ' TRUSTED.md || true)
[ "$n" -eq "$d" ] || fail "$d report sites but $n TRUSTED.md ct-declassify rows"
diff "$g/report" "$g/trusted" >&2 || fail "report sites and TRUSTED.md rows differ (diff above: < report, > TRUSTED.md)"
diff "$g/report-sites" "$g/trusted-sites" >&2 || fail "report site positions and TRUSTED.md rows differ (diff above: < report, > TRUSTED.md)"
echo "declassify-gate: $d declassify sites accounted"
