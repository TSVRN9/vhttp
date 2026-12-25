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
2. MC-14: that a stateless reset ends the connection says nothing yet of its keys.
3. The requirements rows that S1 to S4 and D1 now cover.

## Kept from the branch's first task

docs/roadmap.md, MAX_UNCALLED and the rfc-quantity allowlist with its digest are the merge's to edit, not this branch's.

## HTTP/3's closes over the lives (brief R3 of docs/areas/cl-mplan.md)

**State on 2026-12-25:** the D2 part is on the branch and its full check is still running. The conditions on H3_NO_ERROR and H3_GENERAL_PROTOCOL_ERROR (`few_uni`, `log_few`, `few_told`, `stop_ticked`) are not on the branch yet, so rows
mm-close-app and mm-end-h3 stay open. The table and the notes below, docs/master-theorem.md D1 and D2 and the RCA describe the state with them landed.

| Row | State | Where |
|---|---|---|
| cl-fed-closing | closed | quic `h3s_cut.rs` (`h3s_cut`, in `h3s_pump_closes`): at the close of a pump, what h3 had been given of each stream is the first bytes of its frames, and an end is a FIN's; quictls `closing_read.rs` (`app_closed`) says it of the log; shell `exact::said_acts` gives the life the `Read` acts of that step |
| mm-close-app (D1) | proved but for three parts, each named in `app_known` | shell `closed_h3.rs`, `reasons.rs`; `app_known` in `closes_known`, in `accounts_proved` |
| mm-end-h3 (D2) | proved for the client's unidirectional streams | quic `h3s_fine.rs`; shell `quiet_h3.rs`, `ends_on.rs`; `uni_ends` in `must_end`, in `errors_end` |

How it goes:

- **D1.** The call that closed a connection says why of its own log (`closed_for`): an error in the bytes read, a critical stream reset or refused, or a client that allows too few streams (`log_few`). The unit's `Read` acts
  say the same bytes (`lemma_app_now`). After it the connection logs nothing (`lemma_ended_mute`), so the reason still stands when the close goes out (`ground`, `lemma_app_judged`).
- **H3_NO_ERROR** stands only after a request to stop: a stopping server's step reads the clock after its `Stop` (`theorem::unit_turn`), and the life has that `Tick`.
- **H3_GENERAL_PROTOCOL_ERROR**: `few_uni` (quic `api_spec/credit.rs`) is the limit by the client's transport parameters and MAX_STREAMS frames; each step of `QuicServerApi` ties it to the log (`few_told`), and the shell to the acts.
- **D2** is read off an open connection (`uni_fine`): no unidirectional stream it has read is in error. So a datagram that is not a close went from a connection with none (`quiet`).

Left open, each a row of docs/carryovers.tsv: mm-close-refused, mm-close-hsdone, mm-close-goaway (D1); mm-end-request, mm-end-reset (D2).

### For brief W: two clauses of `master` that refuse a lawful server

Nobody edits a clause alone, so these are histories for a ruling; no clause was changed for them.

1. **`must_close` asks for a close for bytes that HTTP/3 did not parse.** The client sends the HEADERS of a POST on stream 0 without its end; the server answers in full, with FIN. Then a SETTINGS frame comes on stream 0. QUIC gives the bytes
   up as read, and h3 leaves a request stream alone once it has answered it. `h3_read` counts them, so `broken` has H3_FRAME_UNEXPECTED (RFC 9114 §7.2.4) and `ending` asks for a close at once. RFC 9114 §4.1 lets a server answer before
   the request is whole, and RFC 9000 §3.5 lets it discard what comes after. The same after a refused request and after one turned away by a GOAWAY.
2. **`broken` has no H3_CLOSED_CRITICAL_STREAM for a control stream refused before its first byte went out.** The client's STOP_SENDING for stream 3 comes when the server has opened that stream and queued SETTINGS on it, and nothing of it has
   been sent (congestion or amplification). Ours closes with H3_CLOSED_CRITICAL_STREAM (RFC 9114 §6.2.1). `broken` asks for `!never_opened(frames_out, 3)`, so it refuses that code: what is sent does not show that the stream was open, as in MM-133.
