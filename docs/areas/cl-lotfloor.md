# cl-lotfloor: the floor of a discarded lot, and `judged_at` at each datagram (row mm-persist-all)

## Done
A lot of a discardable space is judged at every take (server bug, docs/rca/2026-12-29-lot-judged-late.md). The shell's act list
follows (`woven::pump_acts`), `home_lasting`'s count of `Persist`s holds for a mid-lot one, and `home_judged::awaited` is of the 1-RTT
space alone: what a discardable lot showed is told at once (`told_front`).

For a take that `pc_due` may refuse: `ld_lots::theorem_acked_since` (from `theorem_sent_since`; `floors` now carries `aged` and `stamped`
bounds the clock) says some other space's `acked_at` is no earlier than the lot's last record. With `home_lots::stamps` that gives an `Acked`
act of that space at or after both packets of the pair, which `persistent_judged`'s last conjunct forbids. No caller yet.

## Left
1. `home_judged::excepted` still has `given_up`. Its users: `lemma_judged_gone` (a stale lot: an acknowledged one, whose packets no `Lost`
   act names, and a lost one that `pc_due` refuses, by `theorem_acked_since`); the given-up branch of `lemma_fated_shown` and `told_front`'s
   condition (both: ask `pc_due` of the front lot, not that its space is held; a Pump changes no `space_gen`); `lemma_front_gone` (the 1-RTT
   space only, given up at teardown, where no take runs). `theorem_acked_since` needs `aged(r, i + 1)`, which `floors(r)` gives by reveal.
2. `judged_at` at each `Sent` act within a unit's woven acts, not only at views (`home_judged_life::lemma_judged_range`).
3. With cl-lotarm's second arm of `lost_together`: take `persists_counted` out of `act_ok::window_left`.

## Checked at this head
Modules changed and their direct users: seeds 0-4 (dev) and seed 0 (quick.sh). cargo test of quic, quictls and shell, and ct-check, ran
before the last quic proof-only changes; no exec code changed since. `rfc-quantity`'s digest of `allowed_qs_tp_err` is renewed (only
`rec_init` moved under it). `tools/proof-uncalled.txt` gained two lines here and four on cl-lotarm2: the merge sets `MAX_UNCALLED`.
No crate was run whole. rlimit-seeds, mutants and acceptance have not run.
