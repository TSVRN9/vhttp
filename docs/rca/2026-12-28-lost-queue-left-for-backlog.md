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
- **Catch**: `theorem::sent_ok` says no record waits before a transmit unit's sends or after them, and `settled::clocked_ok` that
  none waits in any slot at a clock read; a turn that skips the drain, or a send that leaves a record, does not verify.
- **Statement**: `uses_rest::again_owed` assumed the empty queue, so `lives_asleep_rest` said nothing of a clock read with a record
  waiting. That conjunct is gone, and the row is closed. A send keeps the queue empty, the eviction of a full table too
  (`conn::rec_room::free_one_b`); the note of 2026-12-28 that it did not was wrong.
- **Evidence**: verification fails with the drain call removed from `transmit_touched` (`transmit_polled` requires the empty queue).
