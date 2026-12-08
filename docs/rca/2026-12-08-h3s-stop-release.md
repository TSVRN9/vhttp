# A request stream h3 forgets at the peer's STOP_SENDING is never released (found 2026-12-08 by H3-WTGT; open, row sc-h3s-stop-release)

- **Defect**:
  - `H3ServerG::feed_all` (crates/quic/src/h3s_pump.rs, H34F4) releases a stream only after a terminal receive event
    (Data with FIN, or Reset), and only if h3 no longer tracks the stream then.
  - h3 forgets a request stream once it has seen the peer's FIN and its own send part is closed (`req_entry_ok`'s
    forget rule).
  - The following order leaves a stream that is never released:
    1. The peer's FIN arrives while h3 still tracks the stream. The request was handed to the application and is
       not yet answered, so `send_open` is still true and `feed_all` does not release.
    2. The peer then sends STOP_SENDING. h3 closes the send part and forgets the stream.
    3. A StopSending event is not terminal, so `feed_all` releases nothing.
  - The transport keeps the stream (it is unreleased) and never credits its slot (MAX_STREAMS, RFC 9000 §4.6).
  - It is a liveness gap, not a close. Only the peer's own stream credit shrinks, one slot per such stream.
- **Escape**:
  - H34-R1 tied release to the terminal receive event. That is the one point where the glue knows the transport's
    receiving part ended, which `h3s_rel` (released implies `rx_ended`) needs.
  - Nothing states the converse: that every stream h3 forgets is released. `feed_all`'s ensures say what a release
    keeps, never that one happens.
  - The application's send path, which closes the send part in the other order, is still a stub, so no ensures
    there covers the slot either.
- **Class**: C10 (resource accounting driven by the peer: here a slot that is never returned, rather than one
  returned too early).
- **Catch**: open.
  - The obligation to add is a liveness clause in `feed_all`'s ensures: after the call, every request stream that h3
    tracked before and does not track now, and that has no queued entry, is released.
  - Proving it needs a `wf` link from h3's `fin_seen` to the transport's `rx_ended`, so that a release on a
    StopSending event keeps `h3s_rel`. That link changes `h3s_es_inv`, which the glue's `pump`, `on_timeout` and
    `on_datagram` rely on.
  - H3-WTGT left it to the coordinator's ruling and did not change it on its own.
- **Evidence**: the order above, step by step, against `feed_all`'s release condition (`term && !tracked &&
  !queued`). `term` is false for a StopSending event.
