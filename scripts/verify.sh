#!/bin/bash --posix
set -eu
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
# A green run must describe a commit: a dirty tree stops here unless VERIFY_DIRTY=1 (then the final line says it vouches for no commit).
pfx="verify.sh:"
# The pinned Verus's own Z3, never a stand-in: tools/incr/z3.py replays answers, for the development loop only.
[ -z "${VERUS_Z3_PATH+set}" ] || { echo "verify.sh: VERUS_Z3_PATH is set; the run of record uses the pinned Verus's own Z3" >&2; exit 1; }
head=$(git -C "$root" rev-parse HEAD) || { echo "verify.sh: git rev-parse HEAD failed" >&2; exit 1; }
"$root/scripts/clean-tree.sh" "$root" || {
    [ "${VERIFY_DIRTY:-}" = 1 ] || exit 1
    echo "verify.sh: tree dirty, not a main-tip run"; pfx="verify.sh (DIRTY TREE, vouches for no commit):"
}
# A Cargo.lock that cargo would rewrite fails here, so every later cargo call can rely on it.
(cd "$root" && cargo metadata --locked --format-version 1 > /dev/null) || { echo "verify.sh: cargo metadata --locked failed" >&2; exit 1; }
# The text gates that take seconds come first, before the hours of proofs.
# Carryover gate (C3, scripts/carryovers.sh): every docs/carryovers.tsv owner is a docs/roadmap.md phase, closed rows'
# evidence resolves, no merged phase owns an open row, TRUSTED.md removal cells name a phase or never (reason), no tracked
# evidence cites an untracked path; rows are closed, never deleted.
"$root/scripts/carryovers.sh" "$root" || exit 1
# Requirements status (C1, scripts/requirements.sh): every docs/requirements.md row has a Status; a ticked row is proved:
# by a verified fn with an ensures, tested-only rows are open work with an owner phase; no row or section goes.
"$root/scripts/requirements.sh" "$root" || exit 1
# Stale-text gate (C2, tools/doclint.py): the identifiers, paths and lines TRUSTED.md, docs/requirements.md and the audits name exist.
python3 -I "$root/tools/doclint.py" "$root" || exit 1
# Script hygiene: every scripts/*.sh has set -eu and pipefail, and ShellCheck finds nothing.
"$root/scripts/lint-scripts.sh" || exit 1
# Text gates (scripts/textgate.sh, the verified crates/textgate): no conflict marker in a tracked file (C21), no Verus escape
# hatch in crates/, the module set and every cfg pinned (aud-s2) but `#[cfg(verus_keep_ghost)]`, which is on in every Verus
# run and so hides nothing from the proofs, no `mod` in a macro call other than verus!, no shipped derived `Debug` in crypto, tls,
# quic or quictls and the test-support ones pinned (C17).
"$root/scripts/textgate.sh" "$root" || exit 1
"$root/scripts/token-gate.sh" "$root" || exit 1
"$root/scripts/gates-wired.sh" "$root" || exit 1
# Stub gate (rule 8, docs/rca/2026-12-09-placeholder-vacuous-guarantee.md): no SC-STUB placeholder body.
"$root/scripts/stub-gate.sh" --strict "$root" || exit 1
verus_ver=$(sed -n 's/^version //p' "$root/tools/verus-pin.txt")
[ -n "$verus_ver" ] || { echo "verify.sh: no version line in tools/verus-pin.txt" >&2; exit 1; }
VERUS_HOME="${VERUS_HOME:-$HOME/.local/opt/verus/$verus_ver/verus-x86-linux}"
PATH="$VERUS_HOME:$PATH"
# Every crate verified at --rlimit 4 (replaces the default per-crate run); quic/quictls fns must stay under 8,000,000.
"$root/scripts/rlimit-gate.sh" "$root" || exit 1
# Seed gate (C11, RCA docs/rca/2026-11-16-smt-order-fragility.md): h3 verified whole under Z3 seeds 0..4, every fn passing
# each seed under its cap or ceiling, so no proof rests on one solver path (9b4 extends it to every crate).
"$root/scripts/rlimit-seeds.sh" h3 5 || exit 1
# Unannotated-MUST gate (req-duvet, scripts/duvet.sh): duvet report, failing on a MUST with neither a citation nor an exception
# that the shrinking tools/duvet-open.txt does not list (docs/conventions.md, "RFC annotations").
"$root/scripts/duvet.sh" || exit 1
# Constant-time check; its crypto report is read by the declassify gate, so pin where it goes.
export CT_TARGET_DIR="${CT_TARGET_DIR:-$root/target/ct}"
export CT_OUT="${CT_OUT:-$CT_TARGET_DIR/out}"
mkdir -p "$CT_OUT"
"$root/scripts/ct-check.sh" > "$CT_OUT/ct-check.log" || { cat "$CT_OUT/ct-check.log"; exit 1; }
cat "$CT_OUT/ct-check.log"
cost=$(sed -n 's/^ct-check: cost \([0-9]*\/[0-9]*\) bounded$/\1/p' "$CT_OUT/ct-check.log")
[ -n "$cost" ] || { echo "verify.sh: no cost line in ct-check's output" >&2; exit 1; }
# Declassify gate (scripts/declassify-gate.sh): the report's declassify sites (every site the roots reach, by
# report_sound) and TRUSTED.md's ct-declassify rows are the same list.
decl=$("$root/scripts/declassify-gate.sh" "$root" "$CT_OUT/crypto/report-crypto.txt" "$CT_OUT/gate") || exit 1
echo "$decl"
d=$(printf '%s\n' "$decl" | sed -n 's/^declassify-gate: \([0-9]*\) declassify sites accounted$/\1/p')
[ -n "$d" ] || { echo "verify.sh: no count in declassify-gate's output" >&2; exit 1; }
# Deps gate (scripts/deps-gate.sh): every crate's direct dependencies (normal, dev, build) equal its lines in tools/deps-allow.txt, and Cargo.lock's packages its pins.
"$root/scripts/deps-gate.sh" "$root" || exit 1
cd "$root"
# Cost-charge gate (9b1 D6a, scripts/cost-charge.sh): every `while` in byteq's avl.rs and quic's frags.rs names the ghost `work`
# in its invariant and charges it in its body, every exec fn there that loops or recurses returns a Ghost<nat> cost its
# ensures read, and no bound callee cost is left unmentioned (structural: the amount charged, per-path use and
# built-then-discarded Ghosts are not checked; cat-C15-semantic-cost).
"$root/scripts/cost-charge.sh" "$root" || exit 1
# Binary gate: crates/crypto's shipped object code must match docs/crypto-binary-digests.txt.
bin=$("$root/scripts/ct-binary.sh") || exit 1
bin=$(printf '%s\n' "$bin" | sed -n 's/^ct-binary: ok (\([0-9]*\) fns)$/\1/p')
[ -n "$bin" ] || { echo "verify.sh: no ok line in ct-binary's output" >&2; exit 1; }
# Quote gate: duvet report exits 0 on a `//#` quote that is not in the RFC text.
"$root/scripts/check-quotes.sh" || exit 1
# Generated-view gate (QC-9): quic's conn vocabulary, step relations, unfold and bridge lemmas are what tools/sc_conn_view.py
# writes from quic::conn today (regenerate and compare), so the bridge Verus checks is the one for the current source.
python3 -I "$root/tools/sc_conn_view.py" --check "$root/crates/quic/src/conn" "$root/crates/quic/src/api_spec" || exit 1
# Generated step relations (docs/rca/2026-12-07-sc-rel-stale.md): the four api_spec files tools/sc_rel.py writes from the ensures
# relations today (regenerate and compare), so a hand edit or a drifted source fails here instead of replacing the generator.
python3 -I "$root/tools/sc_rel.py" --check || exit 1
# Every other generator's output is what it writes today (docs/rca/2026-12-09-generated-check-unwired.md): the QPACK static and Huffman tables, their summaries, and the P-256 group constants.
python3 -I "$root/scripts/gen_tables.py" --check || exit 1
python3 -I "$root/scripts/gen_static_sum.py" --check || exit 1
python3 -I "$root/scripts/gen_p256_group.py" --check || exit 1
# Acceptance ratchet: every error-returning exec fn in verus! carries an allowed_ clause or is in the shrinking baseline.
"$root/scripts/acceptance.sh" || exit 1
# Citation gate (C1): every allowed_*err predicate, close-code fn and code-mapping spec fn carries an RFC citation with a quote
# (the quote text is checked by check-quotes above), and every close-code fn is named by a row of tools/mutants.tsv.
python3 -I "$root/tools/citations.py" cite "$root" || exit 1
python3 -I "$root/tools/citations.py" closes "$root" "$root/tools/mutants.tsv" || exit 1
# RFC-quantity gate (C8): every read in an allowed_*err predicate's body and the spec fns it calls is vouched for as an RFC
# quantity (a `// rfc-quantity:` line, or tools/rfc-quantity-allow.txt, a digest-pinned list) or listed in the shrinking tools/rfc-quantity-open.txt.
"$root/scripts/rfc-quantity.sh" || exit 1
# Mutant registry (C6): every tools/mutants/ patch applies exactly, and every allowed_*err predicate has a row. No gate runs the
# mutants (owner, 2026-12-22): they are a sanity check, the proofs carry the guarantee. scripts/mutants.sh run does it by hand.
"$root/scripts/mutants.sh" registry || exit 1
# Uncalled lemmas (C30, scripts/proof-callers.sh): a proof fn with no caller is listed with why it stays (Verus checks a
# requires only at a call, so an uncalled lemma's premise can drift unsatisfiable unseen).
"$root/scripts/proof-callers.sh" "$root" || exit 1
# Uncalled steps (C9, scripts/exec-callers.sh): an exec method of a trait that nothing calls outside its own impl is
# listed with why it stays (each contract is proved, and nothing says the caller owes the step).
"$root/scripts/exec-callers.sh" "$root" || exit 1
# Gate demos: each cheap gate rejects its canned bad input.
"$root/scripts/gate-demos.sh" || exit 1
# Tests: the unverified adapter (crates/os) has no proofs, so its tests are its only guard.
# crates/x86's tests read the build ct-binary.sh made above: decode_all decodes its whole .text and the tv tests check rows of
# it; diff runs the model against this CPU. Without objdump decode_all would skip, so it must be here.
command -v objdump >/dev/null || { echo "verify.sh: missing tool: objdump" >&2; exit 1; }
b=$root/target/ct-binary
for f in release/os mir/mir-wire.json mir/mir-crypto.json; do
    [ -s "$b/$f" ] || { echo "verify.sh: no $b/$f for crates/x86's tests" >&2; exit 1; }
done
X86_ELF="$b/release/os" TV_OS="$b/release/os" TV_MIR_DUMP="$b/mir/mir-wire.json" TV_MIR_CRYPTO="$b/mir/mir-crypto.json" \
    "$root/scripts/test-gate.sh" "$root" "$CT_OUT/cargo-test.log" --workspace || exit 1
# Every present external client fetches (F13). (The test-floor history ratchet is retired, owner 2026-12-13: tests carry
# no guarantee, rule 10; test-gate.sh still holds each crate to tools/test-floor.txt's current counts.)
"$root/scripts/interop.sh" "$root" || exit 1
# The static executable without libc (docs/x86/runtime.md) builds and imports nothing. The std build stays the shipped one.
"$root/scripts/static-build.sh" || exit 1
# Its byte routines, allocator, system-call wrappers and start-up code are the ones proved in crates/x86.
X86_STATIC="$root/target/static/x86_64-unknown-linux-gnu/release/os-static" cargo test -q --release --locked --manifest-path "$root/Cargo.toml" -p x86 --test image --test stack || exit 1
# The tree must still be the one the run started on: an edit or a commit made mid-run leaves the clean line unearned.
"$root/scripts/clean-tree.sh" "$root" "$head" || {
    [ "${VERIFY_DIRTY:-}" = 1 ] || exit 1
    pfx="verify.sh (DIRTY TREE, vouches for no commit):"
}
echo "$pfx all crates verified, duvet ok, ct ok ($d declassify), cost $cost, no escapes, binary ok ($bin fns)"
