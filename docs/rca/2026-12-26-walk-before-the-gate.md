# The walk over a datagram ended at a packet that the gate then dropped (C5)

**Defect.** `rfc_open_datagram` (quic/protect.rs, and the 1-RTT form in protect_kp.rs) ended its walk over a datagram's packets at the first one in error, handed over what it
had opened and that error, and `on_datagram` then asked the gate. When the gate dropped the packet in error (a duplicate, an Initial from another address, keys gone since), nothing closed and nothing was said,
and the packets behind it were never opened. RFC 9000 §12.2: the receiver of coalesced packets MUST individually process each. A client's Handshake packet behind a second copy of an
Initial in error was lost, and only its retransmission saved the handshake. No client that keeps to the RFCs sends such a datagram, but anyone on the path who has seen the client's first Initial can make its
packet in front (Initial keys are public) and, by a number already used, have the server drop what is coalesced behind it.

**Escape.** Known since phase-cl-processed (row gate-walk-ends) and written down as "the code may be right". The theorem had it as an excuse (`behind_error`: "behind the end of the walk"), so every statement above was met. The excuse
named what the code does, not what the RFC allows.

**Class.** C5 (a check at the wrong place): the walk decided that nothing more matters before the gate had said that the error matters. The other decisions of the walk were looked at for the same fault. A header that does not
parse ends it, as the next packet cannot be found (§12.2). The integrity limit ends it, and the connection closes in the same call (RFC 9001 §6.6). A packet that does not open is passed over and the
walk goes on (§12.2). None other is taken early.

**Fix.** `walk_step`: a packet in error gives no packet, its length, and the error; the walk goes on by the length. All packets that open go to the gate in the datagram's order, and after them the last error is judged as before
(`last_error`). What this changes besides:
- a packet behind the one in error has its turn first, so the one in error may by then be a duplicate, its keys may be gone, or the connection may be draining after a CONNECTION_CLOSE behind it: it is then dropped, where before it closed the
  connection. Each of these is what the gate says of any late packet (§12.3, RFC 9001 §4.9, §10.2.2);
- the connection that a datagram begins is that of its first packet that opens; before, one in error in front of it began it and closed it at once. If the good one names another ID than the datagram's first header, no connection is made (since mended: docs/rca/2026-12-27-first-that-opened.md);
- the count of packets that fail to authenticate, and the key phase, go on past an error.
The last error is kept, not the first, because only the last packet of a datagram can break the rules of key updates (a 1-RTT packet has no length), and that one is then always judged. Two in error in one datagram: row gate-walk-errors.

**What that row leaves is a fault, shown by a run (2026-12-28).** A connection made from RFC 9001 A.2 (it has processed Initial number 2) gets one datagram of 1200 bytes: an Initial number 4 with non-zero reserved bits, an
Initial number 2 with non-zero reserved bits, and a good Initial number 3. Number 3 is taken. The server keeps the error of number 2 alone, the gate drops that one as a duplicate, and the connection stays Open, where
number 4 alone would have closed it with PROTOCOL_VIOLATION (§12.2, §17.2). No choice of one error in the walk is right, since only the gate says which counts: the walk has to hand over each, with its place.

**Catch.** `opened::walk_whole` and `walk_order::none_missed` no longer have a place where the walk ends: each packet that opens is handed over. `excused` and `first_reason` excuse only a packet in error by another in error (`bad`), so
a walk that ends early no longer verifies.

**Evidence.** crates/quic/tests/pipeline.rs `packet_behind_a_dropped_error_is_taken`, `error_in_front_closes`, `first_packet_behind_an_error_begins`; `critic::met::lemma_behind_an_error_rejects`.
