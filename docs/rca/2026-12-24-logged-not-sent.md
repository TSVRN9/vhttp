# A packet in the connection's log that was never sent (cl-tlsens2, 2026-12-24)

- **Defect** (fixed): quic built a close at every level it took for live, and the Handshake level is live from the connection's birth. A close before TLS gave the Handshake keys was so logged as an Initial and a
  Handshake packet; quictls's seal had no keys for the second and passed over it (`protect_keyed_kp`). On the wire the client got the Initial close, which it can read, and nothing wrong. But the log, and
  the life's act made from it, named a packet that was never sent, and master's `sent_allowed` was false of that act (`keys_of` is None, `d != wire`). The same seal passes over a 1-RTT packet at the
  confidentiality limit: nothing bounded the closes a closing connection answers with, so after about 2^10 of them past the limit `transmit` returned a path and no bytes, and the shell sent an empty
  UDP datagram for each packet the client sent.
- **Escape**: `qs_tx_kp` says the bytes are the seal of the log's datagram, and the seal itself says what it leaves out. No statement asked that it leave out nothing.
- **Class**: a record with an entry too many: each such statement says that each entry is right as well as that none is missing.
- **Fix**: in quic, a Handshake packet is built only once TLS has written at that level or the client's Handshake packet was taken (`hs_keyed`), and a connection sends at most `CLOSES_MAX` (1000) closes,
  which is less than what is left between the close at `ku_close_at` and the limit. In quictls, `keyed` says that each level that may send has its keys and how many packets the key phase has sealed, an
  invariant of the glue; `qsg/seal_all.rs` draws from it that the seal leaves out nothing.
- **Catch**: `tx_sealed`, in `transmit_step`, ensures `out.len() == packets_len(..)` of every datagram, and `v_transmit_ok` that it has a packet; `master::sealed_ok` lost its premise, so an act that names a
  packet the bytes lack is refused of the server's own lives (`critic::sealed`; quic's `lemma_poll_empty_dgram_rejects`). With either half of the fix undone, `lemma_dgram_sealed` has no proof.
- **Evidence**: read from the code and its specs (`live_h`, `protect_keyed_kp`), then the proof. No run of the server was made to show it.
