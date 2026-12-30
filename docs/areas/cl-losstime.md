# cl-losstime: no loss time outlives its packet

Row mm-loss-time-kept, closed. The defect and the mend: docs/rca/2026-12-27-loss-time-outlived-its-packet.md.

- **quic**: `SentStore::pop_second_b` and `api_spec::ld_run::evict_recs` (which record an eviction takes), `conn/timers.rs` `lt_ok` and `conn_ld_ok`'s `passed_head` (no loss time without the oldest record passed).
- **shell**: `master::unpassed` in `timer_at`, `hs_pto_at` and `first_pto_at`; `home_wake::lemma_unpassed`. The statement asks more than before: a probe timeout is owed a wake wherever no packet in flight was passed, not only where no ACK named one.
- **Who works near the full table** (echo-held-records): `rs_relose` and `lemma_loss_only` are gone, `has_two_core` is `has_three_core`, `pop_front_b` is `pop_second_b`.
- **Not of this area**: `quic::conn::Connection::new_cid_frames` (`conn::tx_collect`) is over 8M on origin/phase-srv-int (e1526eb95) as it stands: 116.7% at seed 0, the same with and without this branch.
