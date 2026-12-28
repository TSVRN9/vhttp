# cl-lift2-echo: Duty::Done and Duty::Echo of `lives_asleep`

| What | State |
|---|---|
| Duty::Echo over the lives | in `master::lifted` while `tracked` is below `MAX_RECORDS` (before this session) |
| Duty::Done over the lives | now also below `MAX_RECORDS` (before: below `N_DATA`): a lost HANDSHAKE_DONE takes of the probes' reserve (`cc_gated`; docs/rca/2026-12-28-lost-handshake-done-behind-the-probe-reserve.md) |
| both, with all 1024 records in flight | WIP, ruled: close with INTERNAL_ERROR; not built. Records in use ≤ `tracked` is proved for any client (`home_fits::lemma_tracked_any`). Left: the quic close, its ground in `close_known`, the lift (row echo-held-records) |
| mm-loss-time-kept | not worked on |

**For the coordinator.** At every clock read (not only at waits) neither duty is proved: `uses_rest::lives_asleep_rest` (phase-cl-lift2-moves) still has what is sent. No split was agreed by message with cl-lift2-moves; this branch
changes `rest_held::none_owed` (its Done conjunct moved out of the `may_go` block, under `may_fly` and `tracked < MAX_RECORDS`) and `master/rests.rs`, which cl-lift2-hs and cl-lift2-stream change too.

## Stopped at the usage limit (2026-12-28, about 05:45 UTC): WIP

- **Done:** Duty::Done lifted below `MAX_RECORDS`; `home_fits::lemma_tracked_any`. Whole `quic` (seed 0) passed after the last quic change; whole `shell` (seed 0) passes with `lemma_tracked_any` (the tree of e1bb0a6ce).
- **Left:** row echo-held-records (the close) and row mm-loss-time-kept. No code of either is half-written.
- **Next, the close:** (a) `conn/tx_build.rs` `poll_transmit_b` closes with INTERNAL_ERROR (`close_at`, as `conn/tls.rs` does) when a PATH_RESPONSE or HANDSHAKE_DONE is owed, the loss queue is empty and `records_total` is `MAX_RECORDS`. This changes state in `poll_transmit`, so its ensures that keep the phase and close need that case (about 20 `close_spec` ensures in quic mention it; not all are on this path). (b) the ground in `master::errors` (`close_known`), by `lemma_tracked_any`. (c) the lift.
- **Next, mm-loss-time-kept:** `conn/rec_room.rs` `rs_relose` sets no loss time earlier than the one that stands (`if t < was`), because the caller shows that no timer moves earlier (`loss_later`, `lemma_ld_freed`). Start by allowing an earlier loss time there.
