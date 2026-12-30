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
1. (done) What the pairs seen owe at each datagram sent: `sent_persisted::lemma_persisted_end`. At every datagram with a packet in
   flight of a whole life whose client stayed, the pairs seen before it are persisted, or it is the probe of a PTO. The induction
   is `paths_kept`'s, made generic over the property of an act (`unsent_ok`, `lemma_each_sends`, `lemma_next_quiet`);
   `home_judged_life::lemma_open_weaves_judged` and `lemma_ending_weaves_judged` give `judged_at` in front of each datagram, and
   `paths_kept::lemma_persisted_sent` the datagram itself. PATH_CHALLENGE and HANDSHAKE_DONE datagrams are covered: they pass the
   window that is nothing while a lost record waits (`cwnd_gate`). The server needed no change. No caller yet: it is stated over
   `seen_in_run`.
2. Take `persists_counted` out of `act_ok::window_left`, from `lemma_persisted_end`, `home_tidy::lemma_tidy_upto` and
   `home_look::lemma_seen_looked` (branch phase-cl-lotarm2, not merged here), which turns `persistent_seen` into `seen_in_run` under
   `sends_keep`. Needs phase-cl-lotarm2's item 1 (a transmit that evicts), open there; that session is archived.

## Checked at this head
On the tree merged with b26382e05: seed 0 (quick.sh) of each module changed since b26382e05 (`paths_home` and `conn_api` have
nothing to verify), seeds 1-4 (dev) of the modules changed since the merge. quick.sh on seeds 0-4 of the modules near the cap
(`conn::rec_room`, `sent_store`, `conn::sizes`, `ld_run`, `ld_judged`) and on seeds 1-4 of `home_end` and `home_judged`: all ok,
highest 7.43M (`home_end::lemma_stays_till`), then 7.22M (`lemma_stayed_till`) and 6.91M (`lemma_judged_counted`). cargo test of
quic, quictls and shell (596 passed), ct-check and the cheap gates pass; no exec code changed after the tests ran.
`tools/proof-uncalled.txt` gained two lines here over b26382e05, and cl-lotarm2 adds its own: the
merge sets `MAX_UNCALLED`. `rfc-quantity`'s digest of `allowed_qs_tp_err` is renewed (only `rec_init` moved under it). No crate
was run whole. rlimit-seeds, mutants and acceptance have not run.

At 2b95fb1cb (item 1's run lemma): quick.sh on seeds 0-4 of `sent_persisted`, `paths_kept`, `home_judged_life`, `home_fits` and the
direct users `home_excepted` and `act_ok`: all ok, highest 7.30M (`home_judged_life::lemma_cut_hist`). `lemma_cut_body` was over 8M
on seeds 2 and 3 before its split. The cheap gates pass; `tools/textgate-pins.txt` gained the new module. No exec code changed.
