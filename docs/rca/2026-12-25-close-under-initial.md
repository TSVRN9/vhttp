# A close under Initial keys that had to be gone (cl-ensures4, 2026-12-25)

- **Defect**: when a Handshake packet's own frames ended the connection (an ACK of a packet never sent, say), the close went out in an Initial packet beside the Handshake one. RFC 9001 §4.9.1: "a server MUST
  discard Initial keys when it first successfully processes a Handshake packet." The client had discarded its own Initial keys when it sent that packet, so it dropped ours: nothing false reached it.
- **Escape**: `on_gated_one` discarded the Initial space in the arm of a packet that leaves the connection open; the arms of a packet that ended it returned before. The invariant (`spaces_kept`) tied the
  Initial space to the Handshake packets recorded, and a packet that ends the connection is not recorded, so nothing contradicted it. Found writing B5 of the master statement, which had to name the case.
- **Class**: C12: a duty of the open connection left undone at its end. The third of its kind, after `2026-12-24-complete-but-not-told.md` and `2026-12-24-update-after-the-end.md`.
- **Fix**: a packet that ends the connection drops the Initial space too, after the close is recorded (`drop_initial_b`, quic conn/rx_gone.rs).
- **Catch**: `v_dgram_in`, an ensures of every datagram whatever became of the connection, says exactly when the Initial space goes: when a Handshake packet was processed, and at nothing else. Over the lives
  `master::sealed_ok` asks `!discarded` of every packet sent, and the exception for closes (`keys_in_use`, `hs_last`) is gone. A Handshake packet that was refused before its frames were judged (its reserved
  bits, say) was not successfully processed, so it discards nothing.
- **Evidence**: `no_initial_close_for_a_handshake_packet` (quic tests/crypto_level.rs) fails on the old code: the close's packets are Initial and Handshake.
- **Sweep**: what else a processed packet does in the arm of an open connection: it is recorded, acknowledged and counted for the idle timer, none of which a connection that is over owes (RFC 9000 §10.2).
