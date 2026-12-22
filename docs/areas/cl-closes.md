# Area: errors and closes (phase 9b and 9c)

Branch `phase-cl-closes`. Rows owned: `req-9b`, `req-9c`, `aud-F6`, `aud-F7`, `cat-C5` to `cat-C9`, `sc-rfcq-resolve`,
`sc-rfcq-meaning`, `r9a2-vstd`, `r9a2-resolver`.

## End state

1. Every MUST-close is `violates ==> closed with exactly that code`, at the server's top API.
2. Every datagram sent after a close carries that close at the right key level.
3. Every error returned or closed with is one the RFC allows, with a non-vacuity witness.
4. The scripts that check this by reading text (rfc_quantity.py, citations.py's close scan, the acceptance baseline) are
   replaced by Verus statements, or shown to carry nothing.

## The statements that give the requirements rows

| # | Statement | Rows | Status |
|---|---|---|---|
| S0 | `lemma_close_dgram`, `lemma_close_kept` (quictls closing.rs): what is sent after a close, and that it is kept | all, the datagram half | done |
| S1 | A packet-pipeline error closes with its code (`p9c::error_closes`), unless an earlier packet of the datagram ended the connection first; at `receive`, `accept` and both refeeds (`lemma_receive_error`), and over the server's run (`closes_ok`, shell closes.rs) | malformed frames, frames in the wrong space, headers | done |
| S2 | A frame that breaks a state-dependent rule closes with the rule's code: the converse of `conn_close_refused`, per frame arm (`p9c::violations_close`) | flow control, final size, stream limits, connection IDs, CRYPTO buffer | open |
| S3 | An HTTP/3 or QPACK connection error closes QUIC with that code, an application close, and the pump makes no other close once h3 has started (`h3s_pump_closes`, quic api_spec/h3s_closes.rs); `h3_violates` lists the events the RFCs make connection errors. At `receive`, `accept`, the backlog pump, the timer and the reset candidate (closing_h3.rs), and in `closes_ok`, unless an earlier step of the call ended the connection first | RFC 9114, RFC 9204, but for the stream errors | done |
| S4 | What TLS refuses closes with the RFC's code, exactly: `tls_stop` (quictls api_spec/tls_stop.rs) is the close as a function of the state and the CRYPTO bytes received, `None` when the handshake goes on; a TLS alert, a bad transport parameter, a key change over unread bytes, bytes at a superseded level. At `receive`, `accept` and the pump (closing_tls.rs), and in `closes_ok` | RFC 8446, RFC 9001, RFC 9000 §7.x and §18.2 | done |

A row loses `open:9c` only when a statement above reaches `QuicServerApi` for its violation. `closes_ok` is a conjunct of `server_ok`: S2 to S4
add their clause there, so every lemma of this area has a caller.

## The scripts

- `rfc_quantity.py`: docs/design/rfcq-verus.md has the design. Each `true` arm of `frame_refused` becomes a rule over the wire
  trace; S2 needs the same rules, so an arm and its converse are done together.
- Acceptance baseline and `citations.py`: they go when S1 to S4 cover every close and every returned error has a clause.
- `shell_calls.py` (`cat-C9`): last; independent of the rest.

## Order

S1, S3, S4, then S2 frame by frame with its arm of `frame_refused`. S1, S3 and S4 are single statements over proved parts and
carry most rows; S2 needs new received-side trace state.

## Kept from the branch's first task

docs/roadmap.md, MAX_UNCALLED and the rfc-quantity allowlist with its digest are the merge's to edit, not this branch's.
