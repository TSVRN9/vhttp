# A packet refused for a key update hid another connection's reset token (2026-12-31)

- **Defect**: a datagram whose first bytes name connection `b` and whose last 16 are `c`'s Stateless Reset token was not told to `c` where `b` refused its packet with
  KEY_UPDATE_ERROR (a second key update too early, RFC 9001 §6). No packet of the datagram was processed, so RFC 9000 §10.3.1 asks for the check.
- **Mended**: the marks name a close for a key update (`quic::taken_mark::TakenMark::update`), and the gate passes such a close of this datagram where no packet number was
  counted (`units_g::dgram::stood`). `told_token::took_none` is now "no entry that the life keeps (`entry_new`) and no new draining". `c` drains.
- **Escape**: the gate read `shut` ("the pipeline ended `b`") as "a packet did it". The statement left the case to the premise `assembly::resets_answered`.
- **Class**: C6. A condition read off a state that stands for more than the event it is asked about (as 2026-12-31-silent-close-hid-the-reset.md).
- **Catch**: `own_reset::lemma_none_left`: no unit that takes up a datagram leaves the named connection newly draining without a packet of it, or with an entry. The master
  theorem has no premise for the case, so a gate that excuses the server with more fails `lemma_behind_due`.
- **Statement**: `master::received_ok` through `reset_seen`.
- **Evidence**: the proof. No regression test: the refusal is of a packet that authenticated, which is the last of its datagram, so the datagram's last 16 bytes are its AEAD
  tag; to end it in `c`'s token the sender has to forge the tag, which no client of the test does (tried: overwriting the tag makes the packet one that does not open, and
  `b` then stays open). A lawful client never sends such a datagram.
