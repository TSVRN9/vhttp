# The statement owed a reading or a response that a lawful server cannot give (MM-151, MM-160 to MM-163, cl-refusals, 2026-12-25)

- **Defect**: (151) bytes past the end that HTTP/3 had read were owed a reading at every wait from then on (`Duty::Read`). RFC 9000 §4.5 lets the server ignore them. Found and fixed on phase-cl-owes3 too, with the same words.
  (160) a request whose head is whole and whose later bytes end in a stream error (a second header section with pseudo-header fields, say) was owed its response from the head on until our RESET_STREAM went out (`Duty::Reply`).
  RFC 9114 §4.1.2 has the stream reset, and the congestion window may hold the frame back, so the server had to answer what it had given up.
  (161) HTTP/3 turns a request away by the GOAWAYs it wrote; `turned_away` counts those sent. With the GOAWAY waiting for the window or the client's credit, the response was owed (`Duty::Reply`).
  (162) the RESET_STREAM and STOP_SENDING of such a request, H3_REQUEST_REJECTED, had no ground in `frame_ok` when they went out before the GOAWAY or in one datagram with it. RFC 9114 §4.1.1 asks no GOAWAY for a rejection.
  (163) `clogged` lets a request wait while a response's bytes wait. A GOAWAY waits too, though not for the client's credit, as cl-r8 had it (a write needs none): each stream with bytes not acknowledged reserves 96 KiB of the 1 MiB for what we send, so ten
  responses sent and not acknowledged leave no buffer for it, and HTTP/3 answers nothing while output of its own waits. The next acknowledgement ends that.
- **Escape**: the exceptions of `Duty::Reply` were written from the frames sent. What a server has decided and cannot send yet had no place in them. cl-r8 met it when it lifted the proof that no reply is lost (docs/areas/cl-r8.md).
- **Class**: C6. A duty's exception names the frame that shows a decision, where the RFC makes the decision itself the exception.
- **Fix**: `Read` asks that the end was not read; `Reply` has `stream_error`, the words `owes_reset` has. The two go together: where a stream error excuses the response, `Duty::Reset` owes the RESET_STREAM as soon as the window lets it go.
  `turns_away` goes by the GOAWAYs written, as `kept_out_by` does, once the operator asked for a stop; it excuses the response, is a ground of `owes_reset`, and a ground of both frames. `clogged` has `goaway_held`: a stop, a GOAWAY not sent, and
  as many responses not acknowledged as there are buffers (`send_buffers`, ten, from quic's own constants).
- **Catch**: an exception of one duty is the ground of another (`Reset`), in the same words, so that a server which does neither is refused.
- **Evidence**: `critic/refusals.rs`. Accepted: `lemma_read_past_end_rejects`, `lemma_reset_held_back_rejects`, and `lemma_malformed_get_rejects`, a request that the old clause held to its response. Refused: `lemma_unread_byte_rejects`, `lemma_error_unreset_rejects`. Of the GOAWAY, accepted: `lemma_goaway_waits_rejects`, `lemma_rejected_ahead_rejects`, `lemma_goaway_for_memory_rejects`; refused:
  `lemma_turned_away_unreset_rejects`, `lemma_unasked_goaway_rejects`, `lemma_goaway_has_room_rejects`. `lemma_aborted_is_owed_rejects`: whatever RFC 9114 lets us abort is no longer owed a response.
