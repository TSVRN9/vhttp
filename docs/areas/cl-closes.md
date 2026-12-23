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
| S2 | A frame that breaks a rule over the history closes with the rule's code, and a frame closes for nothing else: `frame_must` and `frame_may` (quic rfc_conn.rs), over the packets received (`rx_log`) and the datagrams sent (`out_log`). An invariant of the connection (`conn_frames_lawful`), read at each datagram through `error_stops` | flow control, final size, stream limits, stream states, connection IDs, ACK of a packet not sent, CRYPTO buffer | done |
| S3 | An HTTP/3 or QPACK connection error closes QUIC with that code, an application close, and the pump makes no other close once h3 has started (`h3s_pump_closes`, quic api_spec/h3s_closes.rs); `h3_violates` lists the events the RFCs make connection errors. At `receive`, `accept`, the backlog pump, the timer and the reset candidate (closing_h3.rs), and in `closes_ok`, unless an earlier step of the call ended the connection first | RFC 9114, RFC 9204, but for the stream errors | done |
| S4 | What TLS refuses closes with the RFC's code, exactly: `tls_stop` (quictls api_spec/tls_stop.rs) is the close as a function of the state and the CRYPTO bytes received, `None` when the handshake goes on; a TLS alert, a bad transport parameter, a key change over unread bytes, bytes at a superseded level. At `receive`, `accept` and the pump (closing_tls.rs), and in `closes_ok` | RFC 8446, RFC 9001, RFC 9000 §7.x and §18.2 | done |
| D1 | The converse of all of them, over the run: every unit that left a connection Closing recorded a code for a reason of a closed list (`closes_said`, shell closed_why.rs; the reasons are quictls closing_why.rs's: `rx_why`, `tls_why`, `aead_why`, `h3_why`, or H3_NO_ERROR when the server stops). Every other call closes nothing. Ends without a CONNECTION_CLOSE are shell ended.rs's | every code sent | done over the run; not over the history |

A row loses `open:9c` only when a statement above reaches `QuicServerApi` for its violation. `closes_ok` is a conjunct of `server_ok`: S2 to S4
add their clause there, so every lemma of this area has a caller.

## The scripts

- `rfc_quantity.py`: docs/design/rfcq-verus.md has the design. The rules over the wire trace that replace the arms of
  `frame_refused` are S2's `frame_must` and `frame_may`.
- Acceptance baseline and `citations.py`: they go when S1 to S4 cover every close and every returned error has a clause.
- `shell_calls.py` (`cat-C9`): last; independent of the rest.

## Next

1. Clause D of docs/master-theorem.md over the history: S1 to S4 and D1 speak of the connection's logs; `broken`, `may_close` and
   `ending` (shell master/errors.rs) speak of the datagrams in the history. `frame_must`/`frame_may` against `frame_broken`,
   with what differs: a changed final size and data past it (a SHOULD), a frame for a stream of ours not opened, an ACK of a
   packet that held only PADDING.
2. The numbers of the NEW_CONNECTION_ID frames sent: each repeats an earlier one or has the next number.
3. MC-14: that a stateless reset ends the connection says nothing yet of its keys.
4. The requirements rows that S1 to S4 and D1 now cover.

## Kept from the branch's first task

docs/roadmap.md, MAX_UNCALLED and the rfc-quantity allowlist with its digest are the merge's to edit, not this branch's.
