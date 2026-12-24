# cl-tlsens3: which keys, when, and why a close

Goes on from cl-tlsens2 (docs/areas/cl-tlsens2.md: its decisions stand). Order: B5, B4, D1, D2, E6.

| Clause | State | Where |
|---|---|---|
| **H2** no Handshake keys once TLS is complete, whatever the phase | fixed, proved | quictls `qsg_done_ok`; docs/rca/2026-12-24-complete-but-not-told.md |
| **B5** no packet under discarded keys (`!discarded`) | in work | |
| **B4** we update our keys only when `gen_ok` allows it | open | |
| **D1, D2, E6** | open | needs phase-cl-fed's `h3_seen` |

## Needed of quic (crates/quic is another session's)

1 and 2: as in docs/areas/cl-tlsens2.md (session owes).

3. The Initial keys go with the first Handshake packet processed, also when that packet's own frames close the connection (RFC 9001 §4.9.1; session quicens2). Today such a close goes out in an Initial packet
   too. And quic says nothing of `live_i` on a datagram that closes the connection: `packets_from` and `packet_stops` should say that no space comes back to life, and that Initial is not live after a
   Handshake packet.
