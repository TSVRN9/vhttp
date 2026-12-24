# A packet in the connection's log that was never sent (cl-tlsens2, 2026-12-24)

- **Defect**: open. quic builds a close at every level it takes for live, and the Handshake level is live from the connection's birth. A close before TLS gives the Handshake keys is so logged as an Initial and a
  Handshake packet; quictls's seal has no keys for the second and passes over it (`protect_keyed_kp`). On the wire the client gets the Initial close, which it can read, and nothing wrong. But the log, and
  the life's act made from it, name a packet that was never sent, and master's `sent_allowed` is false of that act (`keys_of` is None, `d != wire`). The same seal passes over a 1-RTT packet at the
  confidentiality limit: a close sent again and again past it would be an empty datagram.
- **Escape**: `qs_tx_kp` says the bytes are the seal of the log's datagram, and the seal itself says what it leaves out. No statement asked that it leave out nothing.
- **Class**: a record with an entry too many: each such statement says that each entry is right as well as that none is missing.
- **Fix**: not yet (row mm-logged-unsent); it is quic's (docs/areas/cl-tlsens2.md, "Needed of quic", 1 and 2). Until then `master::sealed_ok` speaks of datagrams as long as their packets, and `life_ok`, which has no such premise,
  stays open.
- **Catch**: when `out.len() == packets_len(..)` is an ensures of `transmit_step`, a packet passed over no longer verifies.
- **Evidence**: read from the code and its specs (`live_h`, `protect_keyed_kp`). No run of the server was made to show it.
