# A queued write that could go waited behind writes that could not (cl-asleep30, 2027-01-01)

- **Defect**: `flush` spent one of its `F_CALLS` = 16 writes on a queued entry whose stream had no room. A queue holds an
  entry for each answer h3 gives by itself (a CONNECT's 501), and each unacknowledged answer holds a stream's 96 KiB
  reservation, so 10 of them use up the connection's `MAX_SEND_BUFFER` and no later stream has room until one is
  acknowledged. With about 90 such entries queued, a response that had room was tried once in 6 flushes, and the calls
  between handed nothing on while the shell read its clock. `master::moves` allows `Duty::Stream` 1,024 turns with nothing
  sent, which is fewer than 6 pumps of one of 102 queued connections.
- **Escape**: `pq_rr_flush` and `lemma_rr_bound` proved that every entry is written within 7 flushes, and nothing compared
  7 flushes with the bound that a caller of the server is owed. The tests of a crowded queue stop the other streams, which
  takes their entries out of the queue; none left them in it with no room.
- **Class**: C9, composition: a fairness proved per step in units (flushes) that the statement above it does not allow.
- **Fix**: an entry whose stream has no room (`stream_room` is 0) takes none of the 16 writes and none of the
  `B_PUMP` bytes. It is offered one byte, which the connection does not take (a refused stream still leaves the queue,
  as before), and moved to the back. One call passes over at most a queue's worth (`len` <= `H3S_PENDING_CAP`), so its
  cost and memory bounds stay constant (rule 7: `x_flush`, `m_h3s_flush`). `flush` now ensures that what is left to hand
  over falls if **any** queued entry can go, not only one of the first 16. `pq_rr_flush` says that the entries tried,
  16 or more, moved behind the rest; `lemma_rr_bound` and `lemma_h3s_rr_calls` state what they did.
- **Sweep**: the other bounded scans of a queue: `sweep` looks at every entry; the event and backlog steps take the front
  and remove it, so nothing waits behind an entry that stays.
- **Evidence**: `blocked_writes_hold_nothing_back` (crates/quic/tests/h3_server_g.rs) fails without the change.
