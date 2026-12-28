# cl-lift2-echo: Duty::Done and Duty::Echo of `lives_asleep`

| What | State |
|---|---|
| Duty::Echo over the lives | in `master::lifted` while `tracked` is below `MAX_RECORDS` (before this session) |
| Duty::Done over the lives | now also below `MAX_RECORDS` (before: below `N_DATA`): a lost HANDSHAKE_DONE takes of the probes' reserve (`cc_gated`; docs/rca/2026-12-28-lost-handshake-done-behind-the-probe-reserve.md) |
| both, with all 1024 records in flight | WIP, ruled: close with INTERNAL_ERROR; not built. Records in use ≤ `tracked` is proved for any client (`home_fits::lemma_tracked_any`). Left: the quic close, its ground in `close_known`, the lift (row echo-held-records) |
| mm-loss-time-kept | not worked on |

**For the coordinator.** At every clock read (not only at waits) neither duty is proved: `uses_rest::lives_asleep_rest` (phase-cl-lift2-moves) still has what is sent. No split was agreed by message with cl-lift2-moves; this branch
changes `rest_held::none_owed` (its Done conjunct moved out of the `may_go` block, under `may_fly` and `tracked < MAX_RECORDS`) and `master/rests.rs`, which cl-lift2-hs and cl-lift2-stream change too.
