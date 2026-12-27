# A GOAWAY that waited for memory held every response back (cl-replies, 2026-12-26)

- **Defect**: fixed; in the server. `send_response` and `can_send` asked that HTTP/3's queue be empty. A server asked to stop queues a GOAWAY. If ten responses are sent and not acknowledged they hold all the memory for output
  (`MAX_SEND_BUFFER`), and the GOAWAY stays queued; until then no request of that connection was answered.
- **Effect**: requests accepted before the stop (RFC 9114 §5.2: the server completes them) waited for a frame that has nothing to do with them, until the client acknowledged. A client that does not acknowledge holds up itself only.
- **Escape**: the clause has the excuse `goaway_held` since MM-163, argued from the code (row `refusals-pending`): the statement was fitted to the server. That a response has no reason to wait for the GOAWAY was seen only when the premise `replies_due` was to be proved.
- **Class**: C35 A WAIT WITH NO BOUND: one test, "the queue is empty", for work of different streams.
- **Fix**: what waits on our control stream does not count (`pq_ctrl`, `v_idle_spec`): `can_send` is true, and a response joins the queue behind the GOAWAY and is flushed by itself.
- **Catch**: `H3ServerApi::send_response` ensures that `Busy` is returned only if a request's output waits; `shell::held_back::lemma_none_ahead` rests on it and never uses `goaway_held`.
- **Evidence**: `queued_goaway_holds_no_response` (crates/quic/tests/h3_server_g.rs) fails with the old server ("after 10 responses the GOAWAY keeps the next one back").
