# A poll gave packets up and sent nothing

- **Defect**: `Connection::room_short` (`crates/quic/src/conn/rec_room.rs`) made a poll give records up, as lost, whenever
  any probe was owed and the record table was nearly full, also when no owed probe could go: the path's amplification
  budget was spent, the MTU had failed, the level had no keys, or its packet numbers were used up. The poll then sent
  nothing. The records were given up for no packet: the window shrank and frames were owed again for nothing. Fixed:
  records are given up only when an owed probe can go (`probe_due`), so a poll that gives a packet up returns a datagram.
- **Escape**: the eviction was specified by its own effects (`ld_making`, `drains`), and the poll by what it sent. No
  clause joined the two, so a poll with one and not the other satisfied both.
- **Class**: C20 (a condition read from less than the sentence that allows the act). RFC 9002 §6.2.4 offers giving packets
  in flight up only instead of a probe; here it makes room for one, and a probe that cannot go needs none. quinn never
  evicts; ngtcp2 reclaims on a PTO, where a probe follows.
- **Statement**: none broken by itself: §6.2.4 is a MAY. It blocks `persists_counted` (row `mm-persist-all`), whose
  argument needs the send that follows an eviction.
- **Catch**: proof. `poll_transmit_body_b` and `poll_run` ensure `probe_due() ==> r is Some`, and `ld_run::ld_polled`
  says that a poll with no datagram gave no packet up (`unevicted`). A server that evicts for a probe that cannot go fails
  both.
- **Evidence**: the old `room_short` held on a connection whose owed probe could not go (`probe_due()` false): there
  `poll_body` returns no datagram after an eviction, and `ld_polled`'s `unevicted` has no proof. Not run as a demo.
