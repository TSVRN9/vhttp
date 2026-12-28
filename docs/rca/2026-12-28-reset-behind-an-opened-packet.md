# A Stateless Reset behind a packet that opened and was not processed was not compared (2026-12-28)

- **Defect**: `rx.reset_tail` (`open_datagram`, `open_datagram_kp`) was given only where the first packet did not decrypt. A datagram whose first packet opens and of which nothing is then
  processed (a number seen before, a drop by the gate) was never compared with the client's reset tokens. RFC 9000 §10.3.1 lets the check be skipped only where "any packet from a datagram
  is successfully processed". Shown by a run: `crates/quic/tests/pipeline.rs`, `replay_ending_in_reset_token_drains`.
- **Mended**: the walk gives the last 16 bytes of every datagram that could be a reset (at least 21 bytes, the walk not past the integrity limit). The comparison is then made of every
  datagram, which §10.3.1 allows ("This comparison can be performed for every inbound datagram").
- **Escape**: the MUST's words ("when the first packet in an incoming datagram either cannot be associated with a connection or cannot be decrypted") were read as the only case, though the
  permission to skip is narrower than "it opened".
- **Class**: C6. "Opened" taken for "processed" (the twin of docs/rca/2026-12-27-first-that-opened.md).
- **Catch**: `rfc_open_datagram` and `rfc_open_datagram_kp` say the tail of every such datagram, so a walk that leaves it out does not verify.
- **Statement**: `master::received_ok` through `reset_seen`; it is proved of the server's lives but for `resets_left::reset_corner`.
- **Evidence**: the test above failed before the change (`left: Open, right: Draining`).
