# A close for bytes left at Initial dropped the client's max_ack_delay (2026-12-28)

- **Defect**: `quictls` closes with PROTOCOL_VIOLATION when TLS's ClientHello flight gives new keys while CRYPTO bytes are left at Initial (RFC 9001
  §4.1.3), before anything of the flight is applied, the client's transport parameters among it. The closing period, three PTOs (RFC 9000 §10.2), was
  then of the default max_ack_delay of 25 ms. A client naming 1000 ms had its connection dropped after 3.07 s where the statement (`kept_for`, over
  `their_mad`) has 6.0 s. Accepted and refused parameters alike.
- **Mended**: `on_peer_params` takes the flight's earlier error (`first`); `close_unread` hands the parameters over with it (`keep_params`), so the
  connection keeps them and closes with PROTOCOL_VIOLATION still. Run: `crates/quictls/tests/server_g.rs`,
  `unread_bytes_kept_three_pto_of_their_ack_delay` (fails without the fix).
- **Escape**: the pre-check's contract said that nothing of the batch is applied, and no clause said what a close before the parameters does to the
  closing period; `master::gone_ok` excuses connections closed in their first datagram (`gone_excused`), the only ones that reach this.
- **Class**: as `2026-12-28-refused-params-ack-delay.md`: a value an early exit skips and a later computation reads.
- **Sweep**: the other closes before `PeerParams` in a flight: an alert comes with no parameters; `Send` and `Secrets` events follow `PeerParams` in
  the flight, so a refusal at one comes after it.
- **Catch**: `key_changes`' ensures: a refused batch that brings parameters leaves the connection's max_ack_delay the one they name (`mad_of`).
  Without the hand-over it does not verify.
- **Statement**: `master::gone_ok`; the case is within `gone_excused` until the born-closed proof lands (`docs/areas/cl-gone.md`).
