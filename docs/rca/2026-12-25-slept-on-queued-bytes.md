# The server slept on response bytes it could send (owes-lift, 2026-12-25)

- **Defect**: HTTP/3's output waits in the glue's queue (`H3ServerG::pend`) and `flush` hands it to the connection, at most `B_PUMP` =
  4,096 bytes over `F_CALLS` = 16 writes a call. `flush` runs when the application writes, on a datagram, on a timer and in a step of the
  backlog. What a call left in the queue counted as no work: `has_backlog` named the connection's backlog and a held request alone. So
  after a response of 8 KiB the server sent the first half and slept until the client's next datagram or a timer, though the stream's
  queue, the client's credit and the congestion window all had room. No response was lost: an acknowledgement brings the next 4,096
  bytes. The first flight of a response was cut to a third of the initial window, and each round trip after it was short in the same way.
- **What the spec let through**: `has_backlog`'s ensures was an equation, but over what the code asked. `requests::none_owed` had
  `pending.len() > 0` as a reason for not answering the next request, with the words "waits for the client's credit or the congestion
  window", and no clause said that this is what the bytes wait for.
- **Escape**: `response_of_one_mebibyte` has a client that acknowledges every round, so that the next call to `flush` always came. No test
  asked for the size of a flight. It was found when `master::asleep_ok` was to be proved for `Duty::Stream`: the bytes in the queue are
  h3's output, `able` holds for them, and nothing excuses the server.
- **Class**: C9, composition: a bounded step leaves work, and the caller that decides whether to sleep is not told.
- **Fix**: `h3s_flush_due`: the connection is open and the stream of a queued write has room, or only its end is left. `has_backlog` says so,
  through `ConnApi::stream_room`, so the connection stays on the shell's ring (`work_due`) and each step of the backlog, which ends in
  `flush`, moves the next bytes.
- **Catch**: `H3ServerApi::has_backlog`, `QuicServerApi::has_backlog` and `units::work_due` have the clause, and `units_inv` puts each
  connection with work on the ring: at every wait (`requests::at_rest`) no queued write can go on.
- **It ends**: each step tries the first 16 writes and puts those it did not finish at the back. The queue has at most 104, so a write
  whose stream has room is tried within 7 steps, and then moves at least a byte or its FIN, or leaves the queue. This is an argument, not a
  proof: carryover `cl-flush-ends`.
- **Evidence**: `queued_bytes_are_work` (crates/quic/tests/h3_server_g.rs).
- **Left**: a stream's send queue holds 16,384 bytes until they are acknowledged, and all of them together 1 MiB. A window or credit above
  that is not used, and `able` for `Duty::Stream` has no such reason to wait: carryover `mm-send-cap`.
