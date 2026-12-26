# The other streams could keep a stream's bytes unread longer than the clause allows (cl-soon, 2026-12-26)

- **Defect**: fixed; in the server. A backlog step gave HTTP/3 at most 4,096 bytes of the queue's first stream and put the stream last. A stream's window is 64 KiB, so its last byte waited 16 visits, each behind up to
  99 other streams with bytes of their own.
- **Effect**: a client that keeps every other stream in bytes makes its own request wait: 1,600 steps for a window, where E6 (`master::moves`, `rounds`) allows 1,283 with 1 MiB of `initial_max_data`. No other connection waits longer.
- **Escape**: `waits::no_wait_over` bounds the wait for a *step of the connection*. That a step serves the stream that waits was said nowhere but in the premise `moves::done_soon`, which nobody ensured; row `moves-done-soon` called it
  "probably FALSE", and it was.
- **Class**: C35 A WAIT WITHOUT A BOUND: a bound at one level of a schedule (connections), and none at the level under it (streams).
- **Fix**: `B_PUMP` is 8,192 bytes: eight visits a window and one for its end, 1,007 steps at most (`streams::TURNS_MOST`). One step costs at most twice as much in bytes and still a fixed number; the clause's `rounds` did not change.
- **Catch**: `streams::turns_left` counts the deliveries before a byte is handed over. No call raises it (`turn_by`, a clause of `hist_by`), each delivery lowers it (`turn_served`), and it starts at `TURNS_MOST` at most. `soon::lemma_done_soon` carries that to the
  lives, and `moves::theorem_moves` has no premise about it any more. With 4,096 bytes a window is 17 visits and the number starts at 1,903 at most, over the constant and over the 1,283 of the clause.
- **Evidence**: `crowded_stream_is_read` (crates/quic/tests/h3_server_g.rs): 1,600 steps before, 800 after.
