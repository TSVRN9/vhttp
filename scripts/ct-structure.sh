#!/bin/bash --posix
set -eu
set -o pipefail
# ct-structure.sh DIR | --outline: ct-binary's structural checks (docs/crypto-binary-audit.md, "Gate") on DIR/syms
# (ordinal TAB symbol) and DIR/fn/<ordinal> (one normalised function each), as scripts/ct-binary.sh writes them.
# Prints every failing check and exits 1 if any failed. --outline prints every fn the rules name, one per line:
# ct-binary.sh hands them to scripts/ct-inline-lint.sh, so each carries #[inline(never)] and the shape checked is the
# source's, not the codegen-unit partition's (docs/rca/2026-11-16-ct-binary-codegen-units.md).
#
# Rules (RSA exponent rule, owner 2026-11-16 r2: the live exponent loop, not a dead clone, is what is checked; since
# 2026-12-06 the loop is rsasp1's, which the signer calls, and the signer stays one out-of-line fn):
#   body F OP..        F is one out-of-line function and its opcodes are exactly OP..
#   out F              F is one out-of-line function
#   calls F G N eq|ge  F holds exactly / at least N R_X86_64_PLT32 relocations to G
#   straight F         F has no conditional jump (j* but jmp, loop*), no indirect jmp, no cmov*, no set*: every
#                      instruction runs on every call
#   callers G F..      the fns holding a PLT32 relocation to G are exactly F.. (a dead copy can only add a caller)
#   nojcc-between F G  F has no conditional jump or indirect jmp from its byte load (the last movzbl before its first
#                      PLT32 relocation to G) to its last relocation to G: the load of a byte of d, its 8 bits'
#                      extraction and the 8 calls are one straight block. No call, or no movzbl before it, fails
rules='body crypto::bignum::ct_mask mov neg ret
out crypto::p256::scalar_in_range
calls crypto::rsa::rsasp1 crypto::rsa::pow_step_ct 8 eq
calls crypto::rsa::pow_step_ct crypto::bignum::mont_mul_n 2 eq
calls crypto::rsa::pow_step_ct crypto::bignum::select_n 1 eq
calls crypto::bignum::select_n crypto::bignum::ct_mask 1 eq
calls crypto::bignum::cond_sub crypto::bignum::ct_mask 1 eq
calls crypto::p256::p256_public_key crypto::p256::scalar_in_range 1 ge
calls crypto::p256::p256_ecdh crypto::p256::scalar_in_range 1 ge
calls crypto::ecdsa::p256_ecdsa_sign crypto::p256::scalar_in_range 1 ge
calls crypto::ecdsa::attempt crypto::p256::scalar_in_range 1 ge
straight crypto::rsa::pow_step_ct
straight crypto::bignum::ct_mask
straight crypto::p256::sel_pt
calls crypto::p256::sel_pt crypto::bignum::ct_mask 1 eq
straight crypto::p256::lookup_ct
calls crypto::p256::lookup_ct crypto::p256::sel_pt 15 eq
straight crypto::p256::window_ct
calls crypto::p256::window_ct crypto::p256::lookup_ct 1 eq
calls crypto::p256::scalar_mult_ct crypto::p256::window_ct 2 eq
calls crypto::p256::scalar_mult_ct crypto::p256::table_ct 1 eq
straight crypto::p256::point_add_ct
calls crypto::p256::window_ct crypto::p256::point_add_ct 5 eq
calls crypto::p256::table_ct crypto::p256::point_add_ct 14 eq
straight crypto::aes_sbox::sbox16
straight crypto::p256::scalar_or_one
calls crypto::p256::scalar_or_one crypto::bignum::ct_mask 1 eq
callers crypto::p256::scalar_or_one crypto::ecdsa::p256_ecdsa_sign crypto::p256::p256_ecdh
straight crypto::p256::ecdh_good
callers crypto::p256::ecdh_good crypto::p256::ecdh_out
callers crypto::p256::sel_pt crypto::p256::lookup_ct
callers crypto::p256::lookup_ct crypto::p256::window_ct
callers crypto::p256::window_ct crypto::p256::scalar_mult_ct
callers crypto::p256::point_add_ct crypto::p256::table_ct crypto::p256::window_ct
callers crypto::rsa::pow_step_ct crypto::rsa::rsasp1
callers crypto::bignum::select_n crypto::rsa::pow_step_ct
callers crypto::bignum::ct_mask crypto::bignum::cond_sub crypto::bignum::select_n crypto::p256::scalar_or_one crypto::p256::sel_pt
callers crypto::p256::scalar_in_range crypto::ecdsa::attempt crypto::ecdsa::p256_ecdsa_sign crypto::p256::p256_ecdh crypto::p256::p256_public_key
nojcc-between crypto::rsa::rsasp1 crypto::rsa::pow_step_ct
nojcc-between crypto::p256::scalar_mult_ct crypto::p256::window_ct
out crypto::rsa::rsa_pss_sha256_sign'
usage() { echo "usage: ct-structure.sh DIR | --outline" >&2; exit 1; }
[ $# -eq 1 ] || usage
if [ "$1" = --outline ]; then
    printf '%s\n' "$rules" | awk '{ for (i = 2; i <= NF; i++) if ($i ~ /^crypto::/) print $i }' | LC_ALL=C sort -u
    exit 0
fi
x=$1
[ -s "$x/syms" ] && [ -d "$x/fn" ] || { echo "ct-structure: no $x/syms or $x/fn" >&2; exit 1; }
recipe="per docs/crypto-binary-audit.md's recipe (\"Gate\", update protocol)"
errs=0
err() { echo "ct-structure: $*" >&2; errs=$((errs + 1)); }
# fnfile F: the normalised text's path of F, if F is defined exactly once.
fnfile() {
    k=$(awk -F'\t' -v s="$1" '$2 == s { print $1 }' "$x/syms")
    [ "$(printf '%s\n' "$k" | grep -c .)" -eq 1 ] && echo "$x/fn/$k"
}
# relre G: a PLT32 relocation to G, against the symbol or (a call to a local symbol) its .text section, whose v0 name
# ends in G's path: crypto::m::f is _6crypto<len m><m><len f><f>.
relre() {
    m=${1#crypto::}; f=${m#*::}; m=${m%%::*}
    printf '^R_X86_64_PLT32 (%s|\\.text\\._R[^ ]*_6crypto%s%s%s%s)-0x4$' "$1" "${#m}" "$m" "${#f}" "$f"
}
# branch: print the first instruction of stdin that is a conditional jump, loop* or indirect jmp (field 1, or field 2
# after a prefix); flags: the same for cmov* and set*.
branch() { awk '{ for (i = 1; i <= 2 && i <= NF; i++) if (($i ~ /^(j[a-z]*|loop[a-z]*)$/ && $i != "jmp") || ($i == "jmp" && $(i + 1) ~ /^\*/)) { print; exit } }'; }
flags() { awk '{ for (i = 1; i <= 2 && i <= NF; i++) if ($i ~ /^(cmov|set)[a-z]+$/) { print; exit } }'; }
while read -r kind a rest; do
    case $kind in
        body)
            if f=$(fnfile "$a"); then
                [ "$(awk '{ print $1 }' "$f" | tr '\n' ' ')" = "$rest " ] ||
                    err "$a's body is not $rest: re-read it and its callers $recipe"
            else
                err "$a is not one out-of-line function: it was inlined, re-read its callers $recipe"
            fi ;;
        out)
            fnfile "$a" >/dev/null || err "$a is not one out-of-line function: re-read its callers $recipe" ;;
        calls)
            # shellcheck disable=SC2086 # $rest is "G N eq|ge"
            set -- $rest
            if f=$(fnfile "$a"); then
                got=$(grep -cE "$(relre "$1")" "$f" || true)
                if [ "$3" = eq ]; then ok=$([ "$got" -eq "$2" ] && echo 1 || echo 0); else ok=$([ "$got" -ge "$2" ] && echo 1 || echo 0); fi
                [ "$ok" -eq 1 ] || err "$a has $got PLT32 calls to $1, the audit read $2 ($3): the inlining moved, re-read $a $recipe"
            else
                err "$a is not one out-of-line function: re-read it and its callers $recipe"
            fi ;;
        straight)
            if f=$(fnfile "$a"); then
                l=$(branch < "$f"; flags < "$f")
                [ -z "$l" ] || err "$a is not straight-line (first: $l): a branch, cmov or setcc appeared, re-read $a $recipe"
            else
                err "$a is not one out-of-line function: re-read it and its callers $recipe"
            fi ;;
        callers)
            # shellcheck disable=SC2086 # $rest is a list of fns
            want=$(printf '%s\n' $rest | LC_ALL=C sort | tr '\n' ' ')
            got=$( { grep -lE "$(relre "$a")" "$x"/fn/* || [ $? -eq 1 ]; } | sed 's|.*/||' |
                awk -F'\t' 'NR == FNR { k[$1] = 1; next } $1 in k { print $2 }' - "$x/syms" | LC_ALL=C sort | tr '\n' ' ')
            [ "$got" = "$want" ] || err "the fns calling $a are { $got}, the audit read { $want}: a caller appeared or went, re-read every fn that calls $a $recipe" ;;
        nojcc-between)
            if f=$(fnfile "$a"); then
                # the lines after the byte load up to the last relocation to G; a "!" line says why there is no span
                l=$(r=$(relre "$rest") awk '$0 ~ ENVIRON["r"] { if (!a) a = NR; b = NR }
                    !a && $1 == "movzbl" { z = NR }
                    { t[NR] = $0 }
                    END { if (!a) print "!no call at all"; else if (!z) print "!no byte load (movzbl) before the first call"
                        else for (i = z + 1; i < b; i++) print t[i] }' "$f")
                case $l in
                    "!"*) l=${l#!} ;;
                    *) l=$(printf '%s\n' "$l" | branch) ;;
                esac
                [ -z "$l" ] || err "$a has a branch between its byte load and its last call to $rest (first: $l): re-read $a $recipe"
            else
                err "$a is not one out-of-line function: re-read it and its callers $recipe"
            fi ;;
        *) echo "ct-structure: unknown rule $kind" >&2; exit 1 ;;
    esac
done <<EOF
$rules
EOF
[ "$errs" -eq 0 ]
