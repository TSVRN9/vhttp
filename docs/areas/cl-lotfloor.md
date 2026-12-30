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
   `weave(.., n)`, the acts in front of the unit's `n`th own act, and `paths_kept::lemma_persisted_sent` gives from it that at a
   datagram that is no probe and takes none of the records kept for probes, the pairs seen before it are persisted (but those of
   the 1-RTT space given up). Missing:
   - the run-level lemma that calls it, carried over the life as `paths_kept::lemma_kept_upto` carries `kept_act`, with
     `judged_at` from `home_judged_life`'s unit lemmas (`lemma_stopped`, then `lemma_judged_weave_acts`);
   - datagrams that take of the records kept for probes (PATH_CHALLENGE, HANDSHAKE_DONE: `takes_reserve`). `lemma_fits` does not
     give that no lost record waits there, and `window_left` of a life that stays excuses only probes. Not checked whether the
     server can send one with a pair not yet persisted; if it can, the server is to be fixed, not the statement;
   - that the 1-RTT space given up has no datagram after it.
2. With cl-lotarm's second arm of `lost_together`: take `persists_counted` out of `act_ok::window_left`.

## Checked at this head
On the tree merged with b26382e05: seed 0 (quick.sh) of each module changed since b26382e05 (`paths_home` and `conn_api` have
nothing to verify), seeds 1-4 (dev) of the modules changed since the merge. quick.sh on seeds 0-4 of the modules near the cap
(`conn::rec_room`, `sent_store`, `conn::sizes`, `ld_run`, `ld_judged`) and on seeds 1-4 of `home_end` and `home_judged`: all ok,
highest 7.43M (`home_end::lemma_stays_till`), then 7.22M (`lemma_stayed_till`) and 6.91M (`lemma_judged_counted`). cargo test of
quic, quictls and shell (596 passed), ct-check and the cheap gates pass; no exec code changed after the tests ran.
`tools/proof-uncalled.txt` gained two lines here over b26382e05, and cl-lotarm2 adds its own: the
merge sets `MAX_UNCALLED`. `rfc-quantity`'s digest of `allowed_qs_tp_err` is renewed (only `rec_init` moved under it). No crate
was run whole. rlimit-seeds, mutants and acceptance have not run.
