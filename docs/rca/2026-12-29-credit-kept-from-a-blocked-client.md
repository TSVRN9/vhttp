# A client with no credit left got none while half its window waited to be read (2026-12-29)

- **Defect**: `flow::RecvCredit` advertised a larger limit only once less than half the window was left unconsumed. A client that
  filled a gap made a whole window readable at once: it had no credit left and could send nothing, while the server read it
  `B_PUMP` bytes a turn and said nothing until half was read (64 turns of the connection with a window of 1 MiB). RFC 9000 §4.2 has a
  receiver not wait to be asked, "doing so could result in the sender being blocked". The update is now due also where the client has
  used all its credit and the target is above the limit (`credit_due`'s `spent`), for the connection and for a stream, so the first
  delivery that takes any of it gives it. The check is one comparison at the calls that were there.
- **Escape**: `master::owes_data` and `owes_stream_data` owe the update from the moment the credit is used up, and `master::moves`
  gives it one round. Both stood in premises (`lives_asleep_rest`, `moves::keeps`), so no proof met the gate. The quic invariant
  stated the code's own rule (`undue`: half the window), which proves the code does what it does.
- **Class**: a gate of the code stricter than the duty's words, never compared term by term (theorem-clauses, "Read each excuse of
  the statement against the gate it stands for").
- **Catch**: `tests/streams_rx.rs`, `a_client_with_no_credit_left_gets_more_at_once` (turns counted; it failed before the change). In
  quic the duty's own words are now an invariant of `Streams`: where no stream has a gap or a byte delivered and not taken, the
  client's count is below the largest limit it was told or will be (`streams::spent::wf_spent`, `recv_stream::spent_ok`). A gate
  stricter than the words would break it. It carries to the premise: `lives_asleep_rest` no longer asks for `Data` or
  `StreamData` of an open connection whose client has not moved, queued or not (`rest_credit::lemma_slot_heard`, row
  `credit-queued`).
- **Statement**: unchanged.
