# cl-refusals: where `Read` and `Reply` refused our lawful server

The five findings of docs/areas/cl-r8.md, each with its history and the breach next to it in `crates/shell/src/critic/refusals.rs`. RCA:
docs/rca/2026-12-25-reply-while-held-back.md. In all of them the clause was wrong and the server right; no exec code changed.

| Finding | Ruling | The clause now | Accepted / still refused |
|---|---|---|---|
| 1 bytes past an end that was read | real (MM-151, also on phase-cl-owes3, same words) | `Read`: `!h3_read(a, id).1` | `lemma_read_past_end_rejects` / `lemma_unread_byte_rejects` |
| 2 a reset that waits for the window | real for a stream error behind a whole head (MM-160); a stop or a reset by the client was excused already | `Reply`: `!stream_error` | `lemma_reset_held_back_rejects`, `lemma_malformed_get_rejects` / `lemma_error_unreset_rejects` |
| 3 a GOAWAY written and not sent | real (MM-161); so was the same mistake in `frame_ok` (MM-162) | `turns_away` in `Reply`, `owes_reset`, `frame_ok` | `lemma_goaway_waits_rejects`, `lemma_rejected_ahead_rejects`, `lemma_reset_ahead_rejects` / `lemma_turned_away_unreset_rejects`, `lemma_unasked_goaway_rejects`, `lemma_unread_reset_rejects` |
| 4 `pending` without a response | real for a GOAWAY, for memory and not for credit (MM-163) | `goaway_held` in `clogged` | `lemma_goaway_for_memory_rejects` / `lemma_goaway_has_room_rejects` |
| 5 every ground of a reset is an exception | holds, with 2 and 3 mended; no edit | - | `lemma_aborted_is_owed_rejects`, `debt::lemma_owed_whatever_rejects` |

## What the lift of `Reply` needs (for cl-owes3)

`stream_error`, `turns_away` and `goaway_held` are opaque: `reveal` them where they are proved, and nowhere else.

- `stream_error`: the first arm of `rfc_h3_abort`, on the bytes read (`h3_seen(..).req[id]`).
- `turns_away`: the clock was read since the stop, and `kept_out_by` of the final control stream. That HTTP/3's GOAWAYs are a prefix of the final
  ones is enough. It is a ground of `owes_reset` too: a request read and turned away by the *final* GOAWAY must have been reset by then. It was, as a
  GOAWAY names one past the highest request accepted (`h3::conn::shutdown`): one accepted before it is under it.
- `goaway_held`: with `pending` not empty and no response in it, the entry is our control stream's. It has no room (`send_room_spec(3) == 0`), so
  `tx_held` is over `MAX_SEND_BUFFER - res_of(STREAM_SEND_CAP)`, which takes ten parts whose queue is not empty, each with bytes not acknowledged.
  Argued from the code, not proved: that at a wait `pending` is not empty only for want of room (`flush` tries 16 entries a call, and at most ten can
  be served), and that no teardown slot holds a reservation then. Row `refusals-pending`.
- `frame_ok`, RESET_STREAM (tightened at the landing): a ground that HTTP/3 finds in the request, or in a GOAWAY, needs `read_ids(a).contains(id)`.
  It is there: a Data event has a byte or the end (`recv_stream.rs`), and each is an `Act::Read`.
- The grounds of `reset_why` said less than the code does, in two places. Closed for resets by cl-replies, for STOP_SENDING by cl-actok (row `refusals-why`).
