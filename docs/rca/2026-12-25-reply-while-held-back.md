# The statement owed a reading or a response that a lawful server cannot give (MM-151, MM-160, cl-refusals, 2026-12-25)

- **Defect**: (151) bytes past the end that HTTP/3 had read were owed a reading at every wait from then on (`Duty::Read`). RFC 9000 §4.5 lets the server ignore them. Found and fixed on phase-cl-owes3 too, with the same words.
  (160) a request whose head is whole and whose later bytes end in a stream error (a second header section with pseudo-header fields, say) was owed its response from the head on until our RESET_STREAM went out (`Duty::Reply`).
  RFC 9114 §4.1.2 has the stream reset, and the congestion window may hold the frame back, so the server had to answer what it had given up.
- **Escape**: the exceptions of `Duty::Reply` were written from the frames sent. What a server has decided and cannot send yet had no place in them. cl-r8 met it when it lifted the proof that no reply is lost (docs/areas/cl-r8.md).
- **Class**: C6. A duty's exception names the frame that shows a decision, where the RFC makes the decision itself the exception.
- **Fix**: `Read` asks that the end was not read; `Reply` has `stream_error`, the words `owes_reset` has. The two go together: where a stream error excuses the response, `Duty::Reset` owes the RESET_STREAM as soon as the window lets it go.
- **Catch**: an exception of one duty is the ground of another (`Reset`), in the same words, so that a server which does neither is refused.
- **Evidence**: `critic/refusals.rs`. Accepted: `lemma_read_past_end_rejects`, `lemma_reset_held_back_rejects`, and `lemma_get_twice_owed`, a request that the old clause held to its response. Refused: `lemma_unread_byte_rejects`, `lemma_error_unreset_rejects`.
