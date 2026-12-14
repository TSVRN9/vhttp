# An uncalled lemma's premise went unsatisfiable (2026-12-08, H34F6)

- **Defect**: `quic::h3s_pend::lemma_pend_poll` (H3-WTGT, 416f317e) carried the queue's and the FIN links across
  `poll_stream_events` and required `c1.streams.streams == c0.streams.streams`: the stream table unchanged by the poll.
  CONN-EVCAP (06e4f4e3) changed the poll to take the queued events (`conn_poll_step`, `poll_steps`), and a poll may now
  remove released and ended streams. No `conn_step_poll_stream_events` admits the premise when the table changes, so the
  lemma held vacuously for exactly the polls it was written for. H34F6's `pump`, its first caller, could not discharge it.
  Fix (f24f411e): the lemma is restated over `conn_poll_step` (`lemma_poll_same`: the fields the links read are equal
  for every stream that stays), with `lemma_ra_poll` and `lemma_g_poll` beside it, and `pump_core` calls it.
- **Escape**: Verus checks a lemma's `requires` only where it is called. Interface-first work (rule 14) writes the glue's
  lemmas before the fns that call them, so between H3-WTGT and H34F6 the lemma had no caller. CONN-EVCAP verified every
  crate, and this lemma still verified on its own, because a false premise proves anything. No gate asked whether a
  proof fn is used.
- **Class**: C30 UNCALLED LEMMA (new): a proof fn with no caller, so a change elsewhere can make its premise
  unsatisfiable, or its conclusion unusable, and nothing fails until a caller arrives.
- **Catch**: `tools/proof_callers.py` (scripts/proof-callers.sh, run by quick.sh and verify.sh). Every `proof fn` under
  crates/ has a caller (its name occurs in crates/ code with comments blanked, beyond its definitions), or is a `*_rejects`
  non-vacuity witness (mutants.sh check holds each to a mutant row), or is listed in tools/proof-uncalled.txt with why
  it stays. The list only shrinks (MAX_UNCALLED); a listed fn that gains a caller fails until its line goes.
  - 268 proof fns had no caller when the gate came. 232 are parked under carryover sc-proof-uncalled: call, delete or
    give a reason to each. The rest are `lemma_h3s_rr_calls`, an interface-only client lemma (H34F-R12), and the 35
    spec sanity witnesses, which are reasoned.
  - Why not a proof obligation (README order 1): Verus has no general "this requires is satisfiable" check. A
    satisfiability witness per lemma (C28's form) would cost one more lemma per lemma. The caller-or-reason rule puts
    every premise in front of either Verus (at a call) or a reviewer (the reason).
  - Limits: a name match is not a call (a same-named spec fn or local counts), and a caller that is itself uncalled
    counts. The gate carries no guarantee.
- **Evidence**: on phase-sc 20ed3a43, where CONN-EVCAP (06e4f4e3) is an ancestor and h3s_pend.rs:721 still requires
  `c1.streams.streams == c0.streams.streams`, `python3 -I tools/proof_callers.py <20ed3a43 tree> --print` lists
  `quic::lemma_pend_poll` among the uncalled proof fns, so the gate fails on that tree until the lemma gets a caller or a
  reasoned line. On this branch it is called (lemma_g_poll, from pump_core) and the gate passes. Gate demo:
  scripts/gate-demos.sh "proof-callers: a lemma whose only call is commented out".
