# A discard took declared losses from the congestion controller (C6)

**Defect.** Loss detection queues a batch of lost packets, and the controller takes one record a pump (`recovery::state::pump`), judging
persistent congestion at the batch's last record. A datagram between two pumps can discard the packet number space (the first Handshake
packet: Initial; the handshake's end: Handshake). The pump then skipped the rest of the batch as stale: those losses halved nothing, the
judgment never ran, and the send gate (`lost_pending`) opened. On Initial packets sent at 110, 1150, 1155 and 1300 ms with the last
acknowledged, a Handshake packet after three of the five takes left 5985 bytes to send where RFC 9002 §7.6.2 leaves 2400.

**Escape.** `theorem_persistent` spoke of a step that judges, and `theorem_none_on_stale_window` allowed a stale record to wait while a
non-probe went. The demand `losses_counted` asks nothing of a space discarded (`uncounted`). So no statement said a loss declared
before a discard reaches the controller: the space being given up excused it.

**Class.** C6: an excuse (the space is discarded) wider than its ground. RFC 9002 §6.4 takes the packets out of flight; it does not
undo a loss declared before (B.8 judges the lot when it is declared lost).

**Fix.** A discard takes a lost batch out of flight but not away from the controller: the pump still hands it each record (size 0, so
only the window responds), judges persistent congestion at the batch's end, and `lost_pending` counts the batch, so nothing but a probe
or an ACK goes before. One record a pump, as before.

**Second half: the discard with an ACK.** The first fix judged a discarded space's batch only if no ACK of another space came
since it was declared. The packet that discards often carries one (the client's first Handshake packet acknowledges the
server's), so the losses halved the window and collapsed nothing. That guard asked when the ACK came, where RFC 9002 §7.6.2
asks when the packets it names were sent. Now the recovery keeps, per space, the latest send time of a packet detected
acknowledged (`acked_sent`), and a discarded space's batch is judged while no such time of another space is past the batch's
floor (`pc_due`, `sent_floor`). The floor is no lower than the instant before the batch's first record left (`lot_floor`),
which rules no record of it out, so an ACK of packets sent before the lot says nothing against it. A live space's batch is
judged as before, by what was known when it was declared (B.8). Still conservative: an ACK, after the declaration, of a
packet sent after the two but after the floor keeps a discarded space's lot unjudged.
`theorem_persistent` keeps its ensures (no packet of another space acknowledged by the judgment left at or after the first of
the two). Test: `persist_discard`'s second case, "49 + 5985 bytes" on the code before.

**Catch.** `theorem_none_on_stale_window` now ensures that no lost record at all waits where a non-probe goes; `rec_step_pump` and the
pump's ensures say what each take does of a stale lost record; `crates/quic/tests/persist_discard.rs` runs the history.

**Statement.** `act_ok`'s `Counted` arm now lets the controller take a packet acknowledged or lost after its space's keys went
(`master::takeable`), and lets the window grow for none (`critic::clauses::lemma_grows_gone_rejects`,
`lemma_counted_undecided_rejects`). No clause of `master` refuses the old server's history: `losses_counted` still excuses a
discarded space. Open: see `docs/areas/cl-persist.md`.

**Evidence.** `persist_discard` fails on the code before: "9404 bytes went with losses waiting" at `k` = 0.
