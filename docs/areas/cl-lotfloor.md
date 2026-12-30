# cl-lotfloor: the floor of a discarded lot, and `judged_at` at each datagram (row mm-persist-all)

## Done
A lot of a discardable space is judged at every take (server bug, docs/rca/2026-12-29-lot-judged-late.md). The shell's act list
follows (`woven::pump_acts`), `home_lasting`'s count of `Persist`s holds for a mid-lot one, and `home_judged::awaited` is of the 1-RTT
space alone: what a discardable lot showed is told at once (`told_front`).

`home_judged::excepted` no longer lets off the Initial and Handshake spaces once given up: it asks `pc_due` of the front lot, and
`ld_lots::theorem_acked_since` (from `theorem_sent_since`) shows that a lot it refuses has, by `persistent_judged`'s last conjunct,
nothing to show (`home_judged::lemma_refused_none`). Only the 1-RTT space, given up at teardown where no take runs, is excepted.

batch13 (b26382e05) is merged in: one eviction takes `evict_n` records after the oldest
(docs/rca/2026-12-28-eviction-split-one-loss.md).

On the merged tree, batch13's case of a datagram that ends its connection (`woven::cut_ld`: acts woven over the history before the
ending packet) is judged by `home_judged_life::lemma_judged_cut`. That history holds no pump step, so `lemma_judged_step` asks the
floors only of a history that does; that nothing is left owing in it comes of `quic::ld_floor::lemma_owed_frames` over the log
(`quictls::qs_floor::lemma_ran_owed`), not of `lemma_ran_floors`, whose premise on the handshake's failure the shell has no fact for.
`lemma_judged_cut` is five lemmas; with its `hide`s it was over 150% of the cap, without any 28% (dev, seed 0).

## Left
1. What the pairs seen owe at each datagram sent, not only at views. Had: `lemma_judged_weave_acts` ensures `judged_at` of
   `weave(.., n)`, the acts in front of the unit's `n`th own act, at step `stop(.., n)`; where `xs[n]` is a `Sent`, that is the datagram and
   the step of its first packet. Missing: (a) there, no lost record waits (`quic::api_spec::ld_fits::lemma_fits`, of a datagram of records
   that is no probe), then `home_excepted::lemma_judged_counted` gives the pairs persisted but those of the 1-RTT space given up, which no
   send follows; (b) the run-level lemma, as `home_judged_life::lemma_judged_closed` assembles a transmit's weave.
2. With cl-lotarm's second arm of `lost_together`: take `persists_counted` out of `act_ok::window_left`.

## Checked at this head
Modules changed and their direct users: seeds 0-4 (dev) and seed 0 (quick.sh). cargo test of quic, quictls and shell, and ct-check, ran
before the last quic proof-only changes; no exec code changed since. `rfc-quantity`'s digest of `allowed_qs_tp_err` is renewed (only
`rec_init` moved under it). `tools/proof-uncalled.txt` gained two lines here and four on cl-lotarm2: the merge sets `MAX_UNCALLED`.
No crate was run whole. rlimit-seeds, mutants and acceptance have not run.
