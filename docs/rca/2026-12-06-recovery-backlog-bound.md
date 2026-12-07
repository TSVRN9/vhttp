# RCA: `RecoveryApi::push_batch`'s backlog bound could not be met by its caller (found by QC-6)

Status: fixed on phase-sc-qc6 under coordinator ruling R7 (2026-12-06). `records_total` now counts a discarded
space's records until `pump_step` frees them: the stale backlog records and the teardown's nodes. The bound
`backlog.len() < MAX_RECORDS` then follows from `push_batch`'s own count requires, so it is no longer a requires: the
impl proves it (`quic::api::recovery_inv::lemma_push_room`). The connection-side lemma `quic::rec_link::lemma_push_req`
proves every remaining requires from the connection's tie to the view.

- **Defect.** `push_batch` requires `view().backlog.len() < MAX_RECORDS`. The connection has no exec query for the
  backlog's length, so it can only discharge that requires from the view's invariants, and they did not imply it:
  - Every live batch holds at least one unprocessed record, so live batches number at most
    `Σ bl_count <= records_total - |recs|`.
  - A batch of a discarded space (stale) was bounded only by `stale_left <= N · disc`, that is, up to `2N`.
  - `rec_step_discard` took the space's `space_count` out of `records_total` at once. New records could then be sent
    while the stale batches still sat in the FIFO.

  Run: Initial is discarded with about 1000 single-record batches unpumped, and then 1-RTT ACK frames keep pushing.
  `backlog.len()` reaches about `2N`, and `push_batch`'s requires is false. The connection cannot see that coming,
  so it either violates the requires or stops reporting records (§7.4).
- **Escape.**
  - F-QREC's per-method preservation lemmas (`lemma_pres_*`) prove that each relation keeps `rec_inv && rec_acct`
    under its requires. They do not prove that the requires are reachable from what a caller can know.
  - The witness `sat_RecoveryApi` pushes one batch from an empty backlog, which never exercises the bound.
  - The obligation list for QC-6 (carryover `qrec-conn`) named the accounting requires. It left out the FIFO bound,
    taking it to be the trait's own concern.
- **Class.** C25, UNIMPLEMENTABLE CONTRACT, third instance. Here a requires is unreachable from the caller's side. In
  F-QREC's instance a requires admitted an input the invariant could not absorb.
- **Fix (R7, option B).**
  - `rec_inv` states `records_total >= Σ space_count + stale_left + teardown`.
  - `rec_step_discard` leaves `records_total` unchanged.
  - `rec_step_pump` lowers it by one for a teardown node freed or a stale record skipped (`pump_skip`).
  - The FIFO capacity and every ensures stay. The cost: `send_room` and `on_sent`'s gate count the not yet freed
    records, so a send can be refused while they wait. Each `pump_step` frees one, so the wait is bounded by
    `rec_measure`. The relation's doc comment says so.
- **Catch.**
  - For this instance: the FIFO bound is proved inside `push_batch` by `lemma_push_room`. Every live batch has an
    unprocessed record, `backlog_left` is the live counts plus `stale_left`, the pushed space's live count is below
    its `space_count`, and the total is within `records_total <= N`. If R7's accounting regresses, that proof fails.
    `quic::rec_link::lemma_push_req` derives `push_batch`'s other requires from the connection-side tie `store_link`.
    A requires the connection cannot reach fails that lemma.
  - For the class: next to each trait method's preservation lemma (F-QREC's catch), every requires that a caller
    discharges from its own state gets a caller-side lemma that derives it from that caller's invariant, written when
    the caller is filled. A requires that no caller-side lemma proves is the C25 signal.
