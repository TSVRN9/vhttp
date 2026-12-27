# A loss time outlived the packet it was set for (mm-loss-time-kept, 2026-12-27)

- **Defect**: when the record table gives up the oldest packet of a space for a probe (`LdAct::Evicted`), the space's loss time stayed as set for that packet. RFC 9002 §6.2.1: "The PTO timer MUST NOT be set if a timer is set for time threshold loss detection", so the next 1-RTT probe timeout could be up to one time threshold late. `master::due_at` asks for the wait to end by that probe timeout.
  Read off the code, not shown by a run.
- **Mended**: `conn/rec_room.rs`, `rs_relose`: after an eviction, with no Initial and no Handshake packet left and a 1-RTT probe owed, the 1-RTT loss time is that of the oldest packet left (`loss_time_b`), or none. In that state no space has a probe timeout armed, so nothing is armed earlier (`loss_later`, `lemma_ld_freed`: every part of the timer is none or no earlier). `LdAct::LossTime` is one of a poll's steps (`send_act`, `dry_act`).
- **Left** (row mm-loss-time-kept stays open, narrowed): the loss time stays when the new one would be earlier (the path's time threshold shrank since it was set), and before the handshake is complete.
- **Escape**: `rs_freed` ensured `b.view().loss_time == a.view().loss_time`: the proof asked for the stale value, to show that no timer moves earlier. The budget `c_evict` counted a `loss_time_b` that no code made, and its comment said the loss time was cleared.
- **Class**: a value computed from the head of a store that not every op moving the head computes anew. **Sweep**: the other ops that take records out of a store are the ACK and the loss pass (both followed by `loss_time_b`) and the discard of a space (which clears the loss time).
- **Catch**: the ensures of `rs_relose`. It fails without the call of `loss_time_b`.
