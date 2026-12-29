# cl-weave: row mm-quits-settled, weaving the datagram that ends its connection (premise `acts_allowed`)

Takes over cl-resent3 (docs/areas/cl-resent3.md), on its branch. The premise is not yet narrowed.

## Done

- `quictls::qsg::cuts::lemma_receive_cut`: a datagram that takes an open connection out of the open phase gives
  `log_cut(old.ld, new.ld, new.log, old.log.len(), now)`: the history before the call, then each packet's steps, the last packet's
  perhaps in part.
- `shell::ending_heard::lemma_cut_laid`: with `j`, `z` from `qs_ran::cut_at`, the entries in front of the ending one weave through
  `home_log::Rx` as an open connection's do: `sync`, `all_judged`, `a[0]`, `time_of` hold of
  `woven(z, addrs, false, o, a, log_acts(log, n0, j, ..))`.

Neither has a caller yet (`scripts/proof-callers.sh` names both): `woven::whole_one` is their caller to be.

Checked: `scripts/quick.sh quictls/qsg::cuts shell/ending_heard` on seeds 0-4; textgate. Not run: cargo test, the other cheap gates.

## What `lemma_cut_laid` asks, and who has it

- Of the slot before: what `home_slot` and the whole lives hold of an open connection.
- `sents(r.steps) == sents(e.steps)`: a datagram sends nothing. Not yet derived for a call that ends its connection (the open case has
  it inside `judged_run::starts_at`).
- Of the entries `n0..j`: no `no_reply` broken, TLS's draws the unit's, `homebody`. `home_run::lemma_heard_home` gives these for an open
  connection; it has to be asked for the entries of the closed one.
- `homed(r, 0)`: `qsg::went` ensures it of a receive whether or not the connection stays open.

## Left, in order

1. `woven::whole_one`, the datagram arm with the new slot not open: `b` is `woven(z, .., a, xs_front)` with the ending entry's acts and
   what follows put after it (`put_all`), `z` and `j` chosen from `cut_at` (take the least `j`, move 51 of verus-proof-techniques).
2. Every clause of the whole lives over the added recovery acts. The lemmas that today case on `put_all` for a non-transmit unit that
   ends: in `acked_run`, `burst_run`, `fits_run`, `gone_first`, `gone_kept`, `home_end`, `home_fired`, `home_fits`, `home_full`,
   `home_lasting`, `home_room`, `home_rtt`, `judged_run`, `linked_all`, `paths_burst`, `paths_counted`, `paths_kept`, `placed`,
   `quits_told`, `shut_ticks`, `slept`, and `woven` itself. `ending_home` did this for the transmit, over states of the chain; a cut has
   a history (`LdRun`) and no connection state, so lemmas stated over `q.ld` need restating over a history.
3. `settled` also reads `opened_live` and `all_to` (`settling::lemma_home_settled`): both over the woven acts.
4. A `Pump` unit that ends its connection is the same case through another arm.
5. The ending packet's own ACK frames stay undone; an `Opened` behind it stays in `act_ok::order_left`.

## Before merging phase-srv-int

This branch holds cl-quits' old copy of mm-path-backoff's deadline (a0c3ac1a5) and the revert of it (85c42c492). A merge with a branch that
has phase-cl-pathact can silently undo pathact's deadline fix (`quic` path.rs: `challenge_waits`, `deadline`, `pto_us`; the build then breaks
in cids.rs and timers.rs). cl-quits advises `git merge-tree --write-tree --merge-base=6be26028e <ours> <theirs>`; check
`crates/quic/src/path.rs` afterwards. Not tried here.
