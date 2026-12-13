# A frame pending past the poll window waits for an unrelated wake-up (2026-12-13, sc-stream-reset-frame)

- **Defect**: `Streams::poll_frames_b` (crates/quic/src/streams/poll.rs), the only stream-frame source of
  `Connection::poll_transmit_b`, scans at most `POLL_SPAN` (16) entries per call, from its cursor, for each of
  RESET_STREAM, STOP_SENDING, MAX_STREAM_DATA and STREAM. A frame pending on an entry outside that window is not
  polled; if nothing else is due, `poll_transmit` returns `None`. The shell (`UnitsG::transmit_polls`,
  crates/shell/src/units_g/transmit.rs) stops at the first `None` and arms only the connection's timers, none of which
  reads the stream backlog. With more than 16 open streams, a RESET_STREAM (the glue's REJ-R1 cancel), a STOP_SENDING,
  a window update or response data on a stream past the window waits until a datagram arrives or a timer fires; when
  the peer is itself waiting on that stream, nothing arrives and the connection idles out. The sanity test
  `reset_past_the_scan_window_waits` (crates/quic/tests/streams_budget.rs) shows the first poll missing the reset on
  entry 19 and the next one sending it.
- **Escape**: rule 7 made `poll_frames` bounded, and the bound was met by cutting the scan, not by indexing what is
  pending. `poll_frames_b`'s doc says "the relation makes no completeness claim", and no interface states "pending ⇒
  sent": `poll_transmit`'s `r is None` clauses cover ACKs (`v_acks_later`) and probes (`v_probes_out`) only, so a
  transmit that leaves stream frames behind meets every ensures. The stream ops' contracts did not say a frame becomes
  pending either (this row), so there was nothing for a completeness clause to refer to.
- **Class**: PENDING WITHOUT PROGRESS: a bounded poll that may return "nothing to send" while work is pending, and a
  caller that treats that answer as final, with no wake-up tied to the pending work.
- **Closed by**: sc-poll-complete (2026-12-13). The map keeps three pending sets of stream ids on `byteq::avl`
  (`streams/pend.rs`: control frames, owed STREAM data, new STREAM bytes within the stream's credit), exact at every
  entry swap, insert and removal (`EntryMap::ix_ok`, part of `wf`), so no op can leave a due stream out of them.
  `poll_frames_b` picks from them round robin by stream id in O(log n) per frame, each pass ending at its first round
  that sends nothing, and proves `old(out).len() < MAX_REC_FRAMES && budget >= POLL_MIN && nothing returned ==>
  final.tx_clear()` (nothing owed: MAX_DATA, MAX_STREAMS, RESET_STREAM, STOP_SENDING, MAX_STREAM_DATA, a lost range
  or lone FIN, or new bytes with `FLOOR` of connection credit; no `reset_pending` or `stop_pending` on any stream).
  The catch is the proof obligation on `conn_step_poll_transmit`: `r is None ==> new.v_streams_out()` (Open and an
  owed stream frame fitting the 1-RTT packet, `v_stream_fits`, imply `tx_clear`), the `v_probes_out` pattern. The
  sanity test is now `reset_past_the_scan_window_goes_out` (the first poll sends the reset on entry 19).
