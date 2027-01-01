# The room for a held-back close was read at the last clock read before the state went (cl-shutwords, 2026-12-31)

- **Defect**: in the statement, not in the server. `master::progress::shut_unsaid`, the ground of `gone_ok` for a close that the limit of RFC 9000 §8.1 held back, asked that there be no room for it by the last reading of the clock before `Gone`.
- **History** (one client address, never proved): a packet gives a reason to close, its CONNECTION_CLOSE does not fit, the closing period ends. In a later turn the client sends a large datagram, which the closed connection drops but which counts for the address. The slot is still there at the next clock read, and at that read a close would fit, so the statement refused the drop.
- **Escape**: the slot of a closed connection was taken to be removed before the next clock read. A unit that closes leaves it on the backlog, and only a later unit takes it away.
- **Class**: C6, a statement that reads a state at another moment than the server's.
- **Fix** (ruled on by the coordinator): `shut_unsaid` reads the room at the first clock read at or past the end of the period (`first_read_past`). RFC 9000 §10.2: "Once its closing or draining state ends, an endpoint SHOULD discard all connection state." What comes later obliges nothing. It only weakens: the bytes from an address only grow, so no room at the last read is none at the first (`late_room::lemma_room_at_read`).
- **Catch**: `critic::cut_short::lemma_room_after_period_rejects` accepts the history; `lemma_silent_with_room_rejects` refuses a drop where the close had room at that first read.
- **Sweep**: the other grounds of `gone_ok` compare a time and read no count: `end_at`, `idle_at`, the handshake's deadline.
