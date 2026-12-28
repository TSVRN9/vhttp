# A RESET_STREAM for a stream the client had whole

**Defect.** `SendStream::reset` of a stream in "Data Sent" forgot which bytes were acknowledged, and `on_data_acked` did nothing in `ResetSent`. So
when all data and the FIN were sent, the client's STOP_SENDING (or our abort) reset the stream, and the acknowledgment of the data came before the
RESET_STREAM went, or after it was lost, quic sent it though the client had acknowledged everything. RFC 9000 §3.3: "A sender MUST NOT send any of
these frames from a terminal state"; §13.3: a RESET_STREAM is sent "until acknowledged or until all stream data is acknowledged". The client has the
whole stream and ignores the frame, so no harm was seen.

**Fix.** A part that is reset keeps an account of what was in flight (`after_reset::AfterReset`): how many of its pieces are still to be
acknowledged, or that one was lost. When the last is acknowledged and the FIN was, the part ends in `ResetRecvd` and its pending reset is dropped.
`SendStream::wf` says so: in `ResetSent` not all is acknowledged.

**Escape.** The specification said the same as the code: `on_data_acked` ensured nothing changed after a reset, and `lemma_uncut` ("a part reset
whose RESET_STREAM was never told is impossible") rested on it. `hist::frame_written` asked of a RESET_STREAM only its code. The master statement
had the rule (`all_through` in `frame_ok`), and its proof found the bug (row mm-reset-through).

**Class.** C12 (semantics unfaithful): a transition of the RFC's state machine left out.

**Catch.** `hist::frame_written` now refuses a RESET_STREAM of a stream that is over (`told::over_heard`), up to the shell's `hushed::says_new`.
Tests: `reset_dropped_once_all_acknowledged`, `reset_kept_while_something_is_missing` (crates/quic/tests/send_stream.rs).

**Statement.** `master::frame_ok`, `!all_through` of a RESET_STREAM, unchanged. It also refuses one polled between the arrival of an
acknowledgment and the time loss recovery takes it in; that was the server's fault too
(docs/rca/2026-12-28-acknowledged-and-not-yet-counted.md).
