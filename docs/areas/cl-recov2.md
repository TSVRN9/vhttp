# cl-recov2: paths, recovery's acts, used-up keys, of the server's own lives

Goes on from [cl-recov](cl-recov.md). Rows B6, B7, B8, D4 and D5 of [the master theorem](../master-theorem.md).

| Piece | State |
|---|---|
| B6 the address a Handshake packet validates | settled by reading, below; not proved yet |
| B6 over the lives | open: the plan below |
| B7, B8: `Acked`, `Counted`, `Lost`, `Persist` | open |
| D4 | open: needs `gens` of a `Sent` act (phase-cl-tlsens2) |
| D5 | open |

## B6: the address question

quic takes a Handshake packet only on the handshake's own path (`v_gate_spec`, `gate_packet`, conn/rx.rs: `path == hs_path`; an Initial likewise), so no other path can bring the one that validates it.
`path_ev_ok` says only that the path validated is the handshake's, not that the datagram came on it.

## B6: what is missing, in order

1. **quic.** `path_ev_ok`'s `Answered` names a frame of some packet of the datagram, processed or not. `paths_took` ties it to the packets processed, but only while the connection stays open, and never for the
   handshake's path; the close that follows a bad frame is a datagram too. Needed: each `Answered` is a PATH_RESPONSE of a packet processed (`rx_log`), each `Validated` a Handshake packet processed on that path.
2. **quictls.** A relation of a call on the paths, with its cause: what `Recv` adds is at most the datagram's length and on its own path, and 1. over the log's `Got` entries. `conn_on` and `chals_same` say neither.
3. **shell.** Two paths of a slot have different addresses (`path_of` does not say so; `path_for` returns the path that has the address first).
4. **shell.** For each connection and path: what was received there is at most what the history gave its life from that address (`World::owner`), what was sent at least `bytes_to`, and a validated path's
   address `validated`. With `amp_ok` that is the clause at each `Sent`.
5. **The statement.** `bytes_from` counts a datagram that `names` attributes: an ID already given when the clock was last read. The server counts each one its route table delivers, so also one to an ID
   drawn in the turn and not yet told. Either is to be shown the same, or the clause said as RFC 9000 §8.1 has it ("datagrams that are uniquely attributed to a single connection").
