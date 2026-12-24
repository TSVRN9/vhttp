# cl-tlsens3: which keys, when, and why a close

Goes on from cl-tlsens2 (docs/areas/cl-tlsens2.md: its decisions stand). Order: B5, B4, D1, D2, E6.

| Clause | State | Where |
|---|---|---|
| **H2** no Handshake keys once TLS is complete, whatever the phase | fixed, proved | quictls `qsg_done_ok`; docs/rca/2026-12-24-complete-but-not-told.md |
| **B5** no packet under discarded keys | proved over the lives, but for one kind of close (below) | quictls `in_use`, `sealed_in_use` in `tx_sealed`; shell `keys_in_use` in `master::dgrams_sealed` |
| **B4** we update our keys only when `gen_ok` allows it | open | |
| **D1, D2, E6** | open | needs phase-cl-fed's `h3_seen` |

## Decisions

- **B5's one exception is named, not excused.** A close may go out under Initial keys after the Handshake packet that discards them, if no datagram was taken up since: that packet ended the connection, and
  quic keeps the Initial space (need 3 below, row mm-initial-close). `keys_in_use` allows only that: all its frames are closes (`only_close`), and `hs_last` says that no later datagram was taken up. In
  `life_ok` there is no exception. When quic meets need 3, `hs_last` goes from `taken_same`, `in_use` and `keys_in_use`.
- **`hs_last` is said of the log, whatever the phase**, and carried to the acts through `norm`: positions differ between the two, but the count of kept entries does not (`heard_fold::lemma_hs_same`).
- **`qs_complete_ok` holds of a closed connection too** (`Complete` has 1-RTT live), so the Handshake half of B5 needs no exception.

## Needed of quic (crates/quic is another session's)

1 and 2: as in docs/areas/cl-tlsens2.md (session owes).

3. The Initial keys go with the first Handshake packet processed, also when that packet's own frames close the connection (RFC 9001 §4.9.1; session quicens2). Today such a close goes out in an Initial packet
   too. And quic says nothing of `live_i` on a datagram that closes the connection: `packets_from` and `packet_stops` should say that no space comes back to life, and that Initial is not live after a
   Handshake packet.
