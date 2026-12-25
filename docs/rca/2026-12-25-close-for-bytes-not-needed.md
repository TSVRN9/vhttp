# Two clauses on HTTP/3's errors asked for what the server cannot owe (MM-145, MM-146, cl-stmt, 2026-12-25)

- **Defect**: (145) `must_close` was `broken` for HTTP/3's codes: any connection error in the bytes read of a request stream had to end the connection. A server that answered a request in full, refused it, or turned it away needs no more of the
  stream (RFC 9114 §4.1) and may discard what comes (RFC 9000 §3.5); ours does, and was refused when a SETTINGS frame came there.
  (146) `broken` has H3_CLOSED_CRITICAL_STREAM for the client's STOP_SENDING for stream 3 only once something of that stream was sent, as only that shows it was open. Ours opens it, writes SETTINGS and may have no credit to send them; it closes
  with that code, rightly (§6.2.1), and was refused.
- **Escape**: the converse, that our server closes for each error, is proved only for unidirectional streams (`uni_ends`), and that each close has a reason only but for named open arms (`app_known`). Both arms named the gap; the histories were
  written down and waited for a ruling.
- **Class**: C6. One predicate served as what an endpoint may close for and what it must close for. The two differ wherever an RFC lets an endpoint look away.
- **Fix**: `must_close` reads `app_ends`: of a request stream only the bytes read before the server needed no more (`unneeded`: answered, reset, stopped, or first read after the operator asked to stop), and none behind the head of a request that
  HTTP/3 answers itself. `broken` keeps the rest, as a code the server may close with. `app_may` allows the second.
- **Catch**: must and may are two predicates for HTTP/3 as they are for QUIC (`frame_ends` and `frame_broken`).
- **Evidence**: `critic/lawful.rs`: `lemma_junk_after_reply_rejects`, `lemma_refused_unsent_rejects` (the histories, accepted now), `lemma_junk_before_reply_rejects`, `lemma_refused_unopened_rejects` (the breaches, refused).
- **Narrowed at the landing**: a request first read after the stop was not needed even where the GOAWAY lets it in, and our server serves it. Now one of the GOAWAYs written has to turn it away (`kept_out_by`). Refused: `lemma_stop_needs_none_rejects`.
