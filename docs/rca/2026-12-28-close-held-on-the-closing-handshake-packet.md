# A close was held back though a Handshake packet had shown the client's address (cl-gone)

- **Defect**: the handshake's path was validated where a Handshake packet was recorded (`after_frames_b`). The packet that ends a connection is not
  recorded (`shut_gated_b`), so the connection stayed limited to three times what had come, and the CONNECTION_CLOSE for that very packet waited
  until the closing period was over. RFC 9000 §8.1: "Once an endpoint has successfully processed a Handshake packet from the peer, it can consider
  the peer address to have been validated." "Can": holding it was lawful, but `master::validated` counts every Handshake packet opened, so
  `close_fits` said the close could go and no statement about drops after such a close could be proved. The client learned nothing.
- **Escape**: the same split the Initial discard had (2026-12-25-close-under-initial.md): what a processed packet does was done at its record, and
  the packet that closes has none. That fix moved the discard alone. `api_spec/held.rs` wrote the gap down as a fact ("the one that closed it").
- **Class**: C1 (an effect of a step bound to one of the ways the step ends).
- **Fix**: `shut_gated_b` validates the path where the ending packet took the Initial space (`validate_closed_b`).
- **Catch**: a test, `quic/tests/closing_packet.rs` `a_close_for_a_handshake_packet_goes_whatever_was_sent` (it gave no datagram before the fix). The
  proof that refuses the class is `api_spec/held.rs`'s ground for a held close: see docs/areas/cl-gone.md.
- **Sweep**: the other effect of a record at the Handshake level is the Initial discard, done since 2026-12-25. A packet whose frames do not decode
  (`close_on_error`) is refused, not processed (`Act::Refused`, which `master::validated` does not count), and is left as it was.
