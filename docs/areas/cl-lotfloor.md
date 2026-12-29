# cl-lotfloor: the floor of a discarded lot, and `judged_at` at each datagram (row mm-persist-all)

## Done
A lot of a discardable space is judged at every take (server bug, docs/rca/2026-12-29-lot-judged-late.md). The shell's act list
follows (`woven::pump_acts`), `home_lasting`'s count of `Persist`s holds for a mid-lot one, and `home_judged::awaited` is of the 1-RTT
space alone: what a discardable lot showed is told at once (`told_front`).

## Left
1. `home_judged::excepted` still has `given_up`. Three users: a take of a stale lot that `pc_due` refuses (`lemma_judged_gone`), the
   given-up branch of `lemma_fated_shown`, and `lemma_front_gone` (now only 1-RTT). Plan: condition `told_front` on `pc_due` of the
   front lot, not on the space being held; show that at a take with `!pc_due` no pair is judged, by the shell invariant "for a queued
   lost lot `c` and each other space `j`: `acked_sent[j] <= c.floor` or an `Acked` of `j` came after the lot's last record". Its
   push step needs `sent_floor <= floor` there: `docs/areas/cl-persist-floor.patch` (`theorem_sent_floored`), which needs `floored` at
   the step that pushes, so `ld_floor::floors` must say it of every step.
2. `judged_at` at each `Sent` act within a unit's woven acts, not only at views.
3. With cl-lotarm's second arm of `lost_together`: take `persists_counted` out of `act_ok::window_left`.

## Checked at this head
Modules changed and their direct users on seeds 0-4 (dev) and seed 0 (quick.sh); cargo test of quic, quictls and shell and ct-check
before three proofs were split, then `persist_discard` and ct-check again. `scripts/rfc-quantity.sh` is red on the digest of
`quictls::api_spec::qs_ensures::allowed_qs_tp_err` (quictls changed on phase-cl-persist: `qs_step`, `qsg::went`, a `lost_right`
ensures): the merge re-reviews its vouches. No crate was run whole. rlimit-seeds, mutants and acceptance have not run.
