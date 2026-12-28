# Data said again of a stream the client had whole, while its acknowledgment waited

**Defect.** An ACK frame names many packets; loss recovery takes them in one record at a time, in later turns, so that no turn's work grows with what a
client sends. The server polled datagrams meanwhile. Between the frame's arrival and the last record taken in, `quic` did not yet know the stream
was whole, and could put into a datagram a STREAM frame declared lost before, or a RESET_STREAM, of a stream the client had acknowledged to its end.
RFC 9000 §3.3: "A sender MUST NOT send any of these frames from a terminal state". The client drops such a frame, so no harm was seen.

**Fix.** The server empties loss recovery's queue of a connection before it transmits for it, each record a counted step (`count_record`). The
transmit unit says so (`theorem::unit_turn`: `queue_counted`), and the lives' proof reads from it that at each send every acknowledged packet is
counted (`linked_all::settled`).

**Escape.** `quic`'s contracts are about what recovery has taken in: `poll_transmit` sends nothing again that was *reported* acknowledged, and an
acknowledgment not yet reported is outside them. The server's run hypothesis asked nothing of the queue before a transmit.

**Class.** C12 (semantics unfaithful): the RFC's "acknowledged" is when the frame is read; the code's was a step later.

**Catch.** `master::frame_ok`'s `!all_through`, proved of every life with no excuse: it reads the acknowledgments as received, not as counted. A
server that transmits with a record waiting does not discharge `unit_turn`.

**Statement.** Unchanged.
