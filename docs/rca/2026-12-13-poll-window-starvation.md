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
- **Closed by**: not yet (row sc-stream-reset-frame stays open). The catch is a proof obligation on
  `conn_step_poll_transmit`: `r is None ==>` no pending RESET_STREAM / STOP_SENDING / MAX_STREAM_DATA / STREAM data
  that fits the 1-RTT packet (the `v_probes_out` pattern, QC6CUT5-R1), with `Streams::reset_pending` /
  `stop_pending` (this task) as the vocabulary. It cannot be proved over today's body: the fix is an O(log n) index of
  streams with pending control frames and sendable data, polled first (quinn's `pending` queue, quiche's
  `flushable`/`reset` sets), replacing the cursor scan while keeping each call O(d + log n).
