# The period of a connection that a packet ended (MM-181, MM-182, cl-wake, 2026-12-26)

- **Defect**: `master::end_at` reckoned the closing period (RFC 9000 §10.2) with the round trip after all frames of the packet that ended the connection, and with the backoff before any of them. MM-181: an ACK frame of that packet had ended the backoff
  (RFC 9002 §6.2.1) before the frame that closed; `gone_ok` refused a server that then kept the state for three times its PTO. This came with MM-180's fix (the backoff in `kept_for`) and was never on phase-srv-int. MM-182: an ACK frame behind the one
  that closed is not taken by a server that stops there; `due_at` refused its sleep if that sample would have made the PTO shorter, and `gone_ok` its end if it would have made it longer. This one is older.
- **Escape**: `Act::Opened` stands for the whole packet, and `Act::Acked` comes after it, but a connection ends in between: at that act `ending` holds at once. MM-180's critics had no closing packet with an ACK frame. Found while reading what quic
  could prove of the deadline for the lives (e5-deadlines): there the period begins in the middle of a packet.
- **Class**: C6, a statement that reads a state at the end of an act where the RFC's moment lies within it.
- **Fix**: `ended_for`: the period may be the one that any first `n` frames of the packet leave (`kept_cut`), for the path before the packet or after it: the least of them bounds the end from below, the greatest the sleep from above. Other acts that end a
  connection have no inside, and `kept_for` stays for them and for the idle timeout, which no packet just opened can meet.
- **Catch**: `critic::ended::lemma_end_acks_first_rejects`, `lemma_end_acks_late_rejects`; `lemma_upto_one`: nothing else is let through.
- **Evidence**: with `kept_for` in its place both lemmas are false for a packet `[ACK, CONNECTION_CLOSE]` after a PTO, and `[CONNECTION_CLOSE, ACK]` with a sample.
- **Sweep**: the other readers of `rtt` or `pto_count` right after an `Opened`: `pto_at`, `lost_at`, `idle_at` are read at a sleep, after everything is settled; `fate` and `loss_wait` cut the packet by frames already (`rtt_acked`, `waited`); `waits_until`
  begins at a datagram sent; `tries_gen` asks for no more than three PTOs of the packet that brought the keys, whole, and has neither backoff nor an end within it.
