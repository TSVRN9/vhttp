# Area: HTTP/3 and QPACK (cl-httpgaph3)

`crates/h3` against RFC 9110 (what binds an origin server), 9114 and 9204. End state: a spec a reader can hold next to
the RFCs, with none of their MUSTs left open.

## Done

| Item | What |
|---|---|
| rfcgap-empty-host | an http or https authority with an empty host is malformed (`empty_host`) |
| rfcgap-no-content-pieces | after a 204, 205 or 304 head, `send_body` refuses content (`status_no_content`) |
| rfcgap-pseudo-values | `:method` is a token, `:path` begins with `/` or is `*` for OPTIONS (`rfc_token`, `rfc_path_ok`) |
| rfcgap-field-limit-4xx | a header section over our limit gets a 431 (`rfc_too_large`, `err_outs`) |
| mem-gen-tables | the static table's lookup is hand-written code in `qpack/static_find.rs`, not a template string |
| mem-fs-copy | kept by decision, below |
| cookies in trailers | `RequestEnd`'s trailers have their cookie lines joined as a head's are (`SecTrailers`), RFC 9114 §4.2.1 |
| clause A, the bytes written | what the transport was given on a request stream is a prefix of what h3 emitted, the rest queued, FIN last (`h3s_bytes_ok`); over a run each stream holds one whole response (`answers_ok`) |
| clause A, our own streams | the control stream holds our SETTINGS once h3 started, then GOAWAY frames only, their identifiers never increasing; no other stream of ours holds a byte (`control_ok`, `conn_own_ok`, in `answers_ok`; quic `h3s_own.rs`) |
| clause A, the frames sent | every STREAM frame of every datagram a run sends is a piece, at its offset, of what h3 emitted on its stream: a request's (the one response it is owed) or our control stream; it holds bytes or ends a request stream after all of them (`wire_ok`, shell `said.rs`; quictls `said.rs`, quic `h3s_said.rs`) |
| clause A, GOAWAY | until the server is asked to stop, a control stream holds SETTINGS and nothing more; every GOAWAY names a request stream past every one answered, and, on a connection still open, past every one h3 had been fed before the stop (`goaways_ok`, shell `goaway.rs`; quic `h3s_tops.rs`) |
| B10, a reset is final | once a connection sent a stream's RESET_STREAM it sends no STREAM or STREAM_DATA_BLOCKED frame of that stream, every RESET_STREAM of it sent again has the same code, and its Final Size is the most sent on the stream over all its datagrams (`resets_sent`, shell `resets.rs`; quic `h3s_resets.rs`, `streams/hist.rs`) |
| B10, why a stream is reset or stopped | each RESET_STREAM an open connection has sent carries the code of a STOP_SENDING it took, or has a reason in the bytes its STREAM frames carried: a request RFC 9114 has us abort or our GOAWAY excluded (`rfc_h3_abort`), the client's own reset, or a request handed to the application whose response was refused; each STOP_SENDING it has sent carries the stream's one stop code and has a reason of the same kind, the client's own reset excepted (`resets_reasoned` in `reads_ok`, shell `reads.rs`; quic `h3s_why.rs`, `h3s_whyrun.rs`). A view after the connection has left Open says nothing of the resets of its last unit |
| MC-12, MC-13, MC-27, MC-28 | closed |
| MC-21 | its parts are done: received bytes tied to the frames (A1), SETTINGS owed (`conn_own_ok`), the exact response (`reply_to`, httpgapsh); an HTTP/3 error's close and code are session closes's (its S3) |

## Order of the rest

1. cat-C15-h3-outs-drop: session outsdrop's branch, when it is offered.
2. rfcgap-settings-wait (RFC 9114 §7.2.4.2): session halfrtt's branch has it.
3. cat-C11 and tr-51: their h3 parts are done; what is left of the rows belongs to quic and tls.

Waiting for a ruling: rfcgap-authority-chars (an `:authority` or `:scheme` RFC 3986 does not allow is accepted). Refusing
it adds to `request_allowed_err`, which needs the owner's word.

By design, not a gap: h3 cannot make its caller finish a response, so `send_response` gives FIN exactly when `fin` says so;
that the shell always passes it (RFC 9114 §4.1: the server MUST close the stream after a final response) is the shell's.

Not here: RFC 9110 §2.4, §6.6.1, §7.4 and §13 are session httpgapsh's; §10.1.1 waits for the liveness of row units-live.

## Decisions

**No QPACK dynamic table.** We advertise a capacity of 0 and encode with the static table and literals, which RFC 9204
allows. A table would hold per-connection state the peer controls, block streams on the encoder stream, need
acknowledgments and eviction rules (nine MUSTs now excepted), and let an attacker who can mix fields with a secret probe
it by size (§7.1). What it buys is smaller requests, not smaller responses: ours carry a few short fields. hyperium h3
0.0.8 serves with `encode_stateless` and `decode_stateless`, quiche 0.24.6's decoder has no dynamic table, and nghttp3
1.17.0 implements one but its default capacity is 0. Worth
reopening only with a measured workload whose request headers dominate.

**A header section too large is a 431, a trailer section a reset.** RFC 9110 §5.4 asks for a 4xx to the request; once
the header section is delivered the application may have answered. hyperium h3 does the same; quiche closes the
connection with H3_EXCESSIVE_LOAD; nghttp3 only advertises the limit and leaves enforcing it to the application.

**The response's field section is encoded into a temporary, then copied into the frame (mem-fs-copy).** A HEADERS frame
starts with the section's length, unknown until it is encoded. Writing in place would need either a second pass over
the lines, whose table scan costs about 100 units a byte where the copy costs 2, or a frame buffer kept at the section's
bound rather than its exact length for as long as the response waits for flow control. The copy is the cheapest.
