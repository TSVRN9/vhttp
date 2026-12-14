# An ACK that acknowledged nothing new reset the PTO backoff and ran the loss pass (found 2026-12-09, CONN-IMPL)

- **Defect**:
  - `rs_on_ack` (crates/quic/src/conn/rec_ack.rs), the budgeted chain's ACK on `rs`, applies `on_ack_newly_b`
    (`rec_step_newly`: `pto_count = 0`) and the loss pass (`on_lost_b`, `loss_time_b`) on every valid ACK frame,
    whether or not any range covered a record still in flight.
  - RFC 9002 A.7 (`OnAckReceived`) returns right after `DetectAndRemoveAckedPackets` when `newly_acked_packets` is
    empty: no RTT sample, no loss detection, no `pto_count` reset. §6.2.1's "The PTO backoff factor is reset when an
    acknowledgment is received" is the acknowledgment of a packet, which A.7 makes precise; `rec_step_newly`'s own
    comment in api/recovery.rs says "an acknowledgment of a new packet resets the backoff". quiche
    (recovery/congestion/recovery.rs `on_ack_received`: `if self.newly_acked.is_empty() { return ... }` before
    `update_rtt`, `detect_lost_packets` and `pto_count = 0`), quinn and ngtcp2 do the same.
  - Effect: a peer repeating an old ACK keeps the backoff at zero, so probes are not backed off under persistent loss
    (§6.2.1's exponential backoff defeated), and the loss pass runs on stale information.
  - Ruling QC6CUT4-R7 ("reset on every valid ACK", read from §6.2.1 against A.7) is reversed by CIMPL-R2.
- **Escape**:
  - `rs_on_ack`'s contract stated only what it keeps (`rs_ack_kept`: weight, next packet numbers, pieces, epochs,
    clock) and the raised Largest Acknowledged; its functional recovery step was never stated, so no clause compared
    it with A.7's control flow. ConnApi's on_datagram relation carried the recovery only as `conn_rec_kept` (weight not
    rising), which both behaviours meet.
  - The reading was a ruling against an informative appendix, recorded without checking peer implementations.
  - Class C5 (behaviour stated by a keep-only contract: what changes is unconstrained).
- **Class**: C5.
- **Catch** (proof obligation): `conn/rx_rec.rs` `rec_ack_step`, which ConnApi's `conn_step_on_datagram` carries
  through `rx_rec_steps` (QC6-LIFT, CIMPL-R1): with `cnt == 0` acknowledged batches the recovery view must be unchanged
  (`n == o`); the sample, `rec_step_newly` and the loss pass appear only in `rec_ack_after`, behind `cnt > 0`. An
  implementation that resets the backoff on an ACK that moved no record fails that obligation.
- **Fix** (CONN-ACK, branch phase-sc-connack): `RecSpaces::on_ack_range_b` returns whether its range moved a record
  (`moved == (i < j)` beside its `range_cut`); `rs_ack_ranges` ORs them and ensures `rec_acked_batches` with
  `moved <==> cnt > 0`; `rs_on_ack` returns right after the ranges when nothing moved, and only then runs the sample,
  `on_ack_newly_b` and the loss pass (`rs_ack_after`, `rs_ack_loss`). `rs_on_ack` and `on_ack_frame_rs` now ensure
  `rec_ack_step` (the catch above), proved from the stores' `range_cut`, `lost_cut` and `loss_time_of`. Mutant row
  `rs-ack-gate` (tools/mutants) removes the gate and must be killed.
