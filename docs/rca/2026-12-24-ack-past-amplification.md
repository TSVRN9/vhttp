# The master theorem wanted an acknowledgement the amplification limit forbids (MM-100, cl-owes, 2026-12-24)

- **Defect**: `master::due_at` made a server wake `max_ack_delay` after every ack-eliciting packet, unless it had no connection ID to send with. History: the client moves to an address not validated yet and sends one small
  packet there; the server spends three times its bytes on the PATH_CHALLENGE it owes; the client's packet asks for an acknowledgement, and none may go: "an endpoint MUST limit the amount of data it sends to the unvalidated address to
  three times the amount of data received from that address" (RFC 9000 §8). The server sleeps on, and `asleep_ok` refused it. The server was right (`v_ack_fits`); the statement was wrong.
- **Escape**: the probe timeout beside it had the exception, and the critic's good histories have no migration. No lemma compared each disjunct of `due_at` with the term `next_timeout` covers for it.
- **Class**: C12, semantics unfaithful.
- **Fix**: `ack_room`: the address is validated, or the limit leaves 600 bytes, more than the longest datagram that is one ACK. A server with that much room is still held to its delay.
- **Catch**: critic lemmas both ways: `acks::lemma_ack_no_room_rejects` (with no room, only a loss time, a probe that may go or the idle timeout is due), `acks::lemma_ack_overslept_rejects` (with room, a server that sleeps past the delay is
  refused). The table in docs/areas/cl-owes.md sets each disjunct beside quic's term. A proof of `asleep_ok` of the server's own lives would catch the class; it is open (row `owes-lift`).
- **Evidence**: both lemmas verify. There is no concrete history with a migration.
