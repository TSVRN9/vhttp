# A datagram kept for later was not checked for another connection's token (2026-12-31)

- **Defect**: a datagram whose first bytes name a connection still in its handshake can be kept there until its keys come (D13, `stash_after`). Its last 16 bytes may be another connection's
  Stateless Reset token, at that connection's address. The shell told that connection only where the named one took nothing and kept nothing, so it was not told, and no later pass looked
  again (RFC 9000 §10.3.1: the comparison "MUST be performed when a UDP datagram cannot be decrypted").
- **Mended**: `QuicServerApi::receive` takes `spare`; where `units_g::dgram` found another connection for the datagram's token, the named one keeps no datagram (RFC 9001 §5.7 leaves
  keeping it to the server) and the token's connection is told. `theorem::delivered` says the datagram is kept as `stash_after` says, but for such a datagram (`kept_unless_told`).
  The datagram kept before it goes too: it costs that client a retransmission, and only who holds the other connection's token at its address can cause it.
- **Escape**: the telling was written as "the named connection is left as it was", and a kept datagram read as not yet decided. Nothing came back to decide it. The premise
  `assembly::resets_answered` covered the case, so no proof asked.
- **Class**: C6. A duty put off ("it may yet be processed") with no step that takes it up again.
- **Catch**: the theorem's `reset_seen` holds without the premise only if every such datagram's `Told` follows it (`own_reset::all_behind_heard`).
- **Statement**: `master::received_ok` through `reset_seen`.
- **Evidence**: `crates/shell/tests/respond_g.rs`, `a_reset_behind_the_id_of_a_connection_still_in_its_handshake`: red with `spare` forced to false, green with the fix.
