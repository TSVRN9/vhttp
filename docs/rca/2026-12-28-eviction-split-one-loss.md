# An eviction a packet counted one loss as two (C12)

**Defect.** A full sent table with a probe owed makes room by giving packets up as lost (`rec_room::rs_evict`,
`RecSpaces::evict_b`). One eviction took one packet, and `free_room_b` could count it and give up another in the same poll. Where
both were also past the loss time threshold, `master::lost_together`'s second arm (one look for losses declared both) calls them
one loss, and `persistent_judged` judges the pair, while quic judged two lots of one packet, neither persistent
(RFC 9002 §7.6.2). Read from the code; no test shows it: it takes 1022 packets in flight, and data stops at 992 (`N_DATA`), so
only probes and path datagrams fill the rest, in an established connection with a window that large.

**Escape.** The second arm is not proved (`persists_counted`, `docs/areas/cl-persist.md`), so nothing held quic to it. quic's own
`theorem_persistent` speaks of the batches quic makes and says nothing of which packets one batch must hold.

**Class.** C12: two parts read "declared lost together" differently: the statement as one look, the server as one batch.

**Fix.** In a space where an ACK frame came (only there can a packet be due by time, §6.1) one eviction gives up the three oldest
packets as one lot (`ld_run::evict_n`, `sent_store::pop_three_b`); elsewhere one, as before. Three packets free the room an
eviction is for, so no second one follows in the poll. Such a lot can itself show persistent congestion, by the ordinary rule.

With the loss time kept (docs/rca/2026-12-27-loss-time-outlived-its-packet.md) the lot is the packets after the oldest, which
stays: the space must count five records, the lot is records 1 to 3 (record 1 alone where no ACK frame came), and an
`acked_before` among them passes to the record after the lot (`ld_run::evict_recs`, `sent_store::evict_ents`). A batch of
such a lot starts at `ld_run::lot_lo` of its step, which every lemma over a batch's records now says.

**Catch.** `ld_run::evicted_step` says how many one eviction takes; `rec_step_push` puts them in one batch, and `ld_floor`'s
floor invariant covers it. That a poll makes at most one eviction is read from `free_room_b`, not ensured: the second arm's
proof (row mm-persist-all) is what will hold it.
