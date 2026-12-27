# Output that could never be sent held a response back (cl-replies, 2026-12-26)

- **Defect**: fixed; in the server. HTTP/3's queue of output (`pend`) kept entries of streams already reset. A client makes one with a STOP_SENDING for a request stream it has not used, then a request that HTTP/3 answers itself (a CONNECT):
  the stream is reset and the answer is queued behind the reset. A flush tries 16 entries, and `send_response` refused (`Busy`) while anything was queued. One datagram can bring more than 16 such streams.
- **Effect**: a request of the same client waited behind them: 4 steps of its connection in the tests, and up to 6 pumps in a row with nothing sent for the application. No client was shown to stretch it without end, and no proof said that it could not.
  Other connections were not touched.
- **Escape**: E6 over the lives (`moves::theorem_moves`) took "at most 100 pumps leave other output in the way" as a premise (`few_late`, row `moves-replies-due`), and nobody ensured it. The tests allowed 8 steps.
- **Class**: C35 A WAIT WITH NO BOUND: a queue that holds work nobody can do any more.
- **Fix**: each call that flushes first drops the entries of streams that are reset (`h3s_live.rs`). So between calls each entry of a request stream has bytes left and a stream that still takes them.
- **Catch**: `pend_live` is a clause of the glue's invariant, and `h3s_waits::lemma_entry_waits` says what is left: an entry waits only while fewer bytes were sent on its stream than HTTP/3 wrote, so for the client's credit or a window.
  `shell::held_back::lemma_none_ahead` takes that to the lives: where a response is owed and could go out, no output waits before it. The premise is gone.
- **Evidence**: `stopped_streams_do_not_starve` and `stopped_streams_leave_the_queue` (crates/quic/tests/h3_server_g.rs) ask for 1 step and for no pump with output left; with the old server they fail (4 steps; 6 pumps).
