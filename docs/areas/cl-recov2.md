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

1. **quic. Done.** `conn_took_logged` says that each validation a datagram adds to a path is by a packet processed in it (`path_by.rs`, `paths_by`), however the connection ended: a Handshake packet on
   that path, or a PATH_RESPONSE with the data, on any. `lemma_validated_by` gives the packet's place in `rx_log`; `critic::lemma_datagram_validates_unasked_rejects` refuses a path validated by nothing.
2. **quictls.** A relation of a call on the paths, with its cause: what `Recv` adds is at most the datagram's length and on its own path, and 1. over the log's `Got` entries. `conn_on` and `chals_same` say neither.
3. **shell.** Two paths of a slot have different addresses (`path_of` does not say so; `path_for` returns the path that has the address first).
4. **shell.** For each connection and path: what was received there is at most what the history gave its life from that address (`World::owner`), what was sent at least `bytes_to`, and a validated path's
   address `validated`. With `amp_ok` that is the clause at each `Sent`.
5. **The statement.** `bytes_from` is wrong for a lawful server: it leaves out datagrams to an ID the client retired and to one not yet told when the clock was last read. The connection counts both, as RFC 9000
   §8.1 asks ("all of the payload bytes received in datagrams that are uniquely attributed to a single connection"): the table routes every ID issued, retired ones too (quic `cid_route.rs`), and none is ever
   issued twice. It has to count what the table routes, no less and no more: `blocked` reads the same sum as an excuse. So: every ID drawn for the connection before the datagram came, and the client's first ID until
   the turn after the first Handshake packet (`names_first`). The second needs phase-cl-quicens2, where that packet, and nothing else, takes the first ID out of the table.
