# A request stream h3 forgets at the peer's STOP_SENDING is never released (found 2026-12-08 by H3-WTGT; closed by ruling H34F-R18, row sc-h3s-stop-release)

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
- **Catch** (ruling H34F-R18):
  - The glue's `wf` gains `h3s_fin_ok` (crates/quic/src/h3s_pend.rs). Every request stream whose FIN h3 has seen is
    drained: the transport's receiving part ended and holds no event for h3. `feed_event` keeps it through
    `lemma_fin_feed_data`. `h3_kept` (via the h3 lemma `lemma_fin_seen_data`) says h3 sees a FIN only at a FIN event,
    which is terminal.
  - `feed_all` asks h3 whether it tracks the stream named by a STOP_SENDING before feeding it. It then calls
    `release_fed`, which releases the stream after a terminal event, or after a STOP_SENDING once h3 has dropped
    the stream and nothing is queued for it. The release is proved the way a terminal one is:
    `lemma_es_release_drained`, `lemma_batch_release` and `lemma_pend_release`.
  - The proof obligation that closes the class is `release_fed`'s ensures. A request stream that h3 lets go of at
    the event just fed, with no queued entry, is freed (`h3s_freed`: while the transport holds streams, the stream
    is released). The terminal event and the STOP_SENDING case are both stated against the event itself and h3's
    state before it, so neither can be skipped vacuously. Dropping the release on either path fails that ensures.
  - The third place h3 lets go of a stream, after the queued final write leaves, is `flush`'s `release_done`
    (ruling H34F-R17).
- **Evidence**: the order above, step by step, against `feed_all`'s release condition (`term && !tracked &&
  !queued`). `term` is false for a StopSending event.
  - Checked against the fix: with the StopSending release removed from `release_fed`, the ensures fails on the
    STOP_SENDING path.
