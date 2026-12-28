# A packet found lost could wait for its bytes to go again while the turn sent other things (2026-12-28)

- **Defect**: loss recovery keeps what it has found acknowledged or lost as a queue of records, and the connection took them in a
  bounded pump that only ran inside a main step or one backlog step. A transmit could be built with records still queued: a lost
  frame then went only in a later turn, and a queue of 1024 records drained at one record a backlog step. RFC 9000 §13.3: "Data sent in
  CRYPTO and STREAM frames is retransmitted until all such data has been acknowledged", and a loss detected is to be repaired. The server
  now drains the slot's queue (`Units::drain`, `conn_step_counted`, within `cost_ok`) before every transmit (`server::transmit_touched`),
  so no record waits at the transmit's first poll.
- **Escape**: `lives_asleep_rest` and `moves::keeps` were premises of `master`, so no proof asked that a lost record be in hand at a clock
  read. Found by reading (docs/areas/cl-asleep2.md, row moves-lost-queue); no run showed it.
- **Class**: C9 (a bound proved per function, not composed): each call was bounded, nothing said the queue is empty when the server sends.
- **Catch**: `server::transmit_touched` ensures `!v_has_records` of the connection at the transmit's first poll; a turn that skips the
  drain does not verify.
- **Statement**: `lives_asleep_rest` still holds this as a premise (row moves-lost-queue stays open until `moves::keeps` and the premise are
  narrowed). Left open: a record a transmit evicts from a full table waits until the next drain of its slot (docs/areas/cl-lostq.md).
- **Evidence**: verification fails with the drain call removed from `transmit_touched` (the ensures has no other source).
