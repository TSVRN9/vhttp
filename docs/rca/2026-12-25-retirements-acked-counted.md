# A client was closed for retirements it had acknowledged (mm-close-ids, cl-causes, 2026-12-25)

- **Defect**: `PeerCids::on_new_cid` closed with CONNECTION_ID_LIMIT_ERROR when a Retire Prior To left more than 16 retirements outstanding, and counted one as outstanding until loss recovery's queue had reported the packet that
  carried it, one packet a step. A client that acknowledges sixteen RETIRE_CONNECTION_IDs and asks for the next retirement in the same packet, or the one behind it, was closed though it had left none open. The RFC lets a server close
  for "connection IDs in need of retirement" (§5.1.2); those acknowledged are not.
- **Escape**: the statement had an arm of its own for this close (`ids_piled`) that counted every ID ever told to be retired, and a row that called the difference one of counting. No test acknowledged and retired in one packet.
- **Class**: a limit that ends the connection, checked against a count that lags what the client can know. A MAY-close is used where a SHOULD (limit what is not acknowledged) lets the server wait.
- **Fix**: no close for it at all. At most 16 RETIRE_CONNECTION_IDs go unacknowledged (`PeerCids::retire_ready`), and the rest wait in order as one range of numbers (`retire_next`..`largest_rpt`), so memory stays constant however far
  the client jumps, and a Retire Prior To costs the same for one number as for a million (it was a queue entry each). The lagging count now delays a retirement by a step and ends nothing.
- **Catch**: `close_known` allows CONNECTION_ID_LIMIT_ERROR for `broken`'s cause alone (too many active IDs, §5.1.1), so any such close for a count of retirements fails the proof; `critic/closes.rs` `lemma_groundless_rejects`
  takes no premise about them. That waiting ones go as soon as they may: `cids_clear` after each poll that sends nothing.
- **Evidence**: `crates/quic/tests/cid.rs`: `rpt_jump_retires_unseen` (a jump of 997, sent by sixteens), `retire_backlog`, `replay_of_retired_seq_with_many_owed`.
- **Also found**: `Duty::Retire` owed every retirement at once, which refused a server that keeps to that SHOULD (MM-156, put right).
