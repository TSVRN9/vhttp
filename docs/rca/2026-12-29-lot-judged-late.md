# A discardable space's lost lot was judged only at its last record (C6)

**Defect.** The controller takes one record of a lost batch a pump and judged persistent congestion at the last. For the Initial and
Handshake spaces a datagram between two takes can discard the space and, in the same or a later packet, acknowledge a packet of
another space sent after the batch's floor. `pc_due` then refused the judgement: both packets of a persistent pair were already with
the controller, and the collapse to the minimum window was lost. On Initial packets sent at 110, 1150, 1155 and 1300 ms with a
Handshake packet written between the first two and acknowledged in the discarding datagram, 49 + 5985 bytes went where RFC 9002
§7.6.2 leaves 2400 (`persist_discard::an_ack_read_after_the_two_were_counted_keeps_the_persistent_congestion`).

**Escape.** `docs/rca/2026-12-28-discard-dropped-losses.md` fixed the taking of a discarded lot and guarded the judgement by the ACKs
read since, and `theorem_judged` spoke of the last take alone. The statement judges a pair when the controller takes the second of the
two (`persistent_judged`), so it demanded the `Persist` the server withheld; no proof had yet reached that demand for a lot with a
datagram between two of its takes.

**Class.** C6: a judgement made later than the fact it rests on is complete, with a guard that reads the present.

**Fix.** A lot of a discardable space is judged at every take, over the records taken (`pc_takes`, `pc_upto`): it declares at the take
that first shows a pair (`pc_hit` against `pc_before`). The 1-RTT space, never discarded while records are taken, is judged at the
batch's last, as before. Later lost records of a lot that has declared start a further congestion event as any loss does, which only
narrows the window.

**Catch.** The invariant `home_judged::told_front` says of every reachable state that what the records taken of a discardable lot show
has its `Persist` among the acts. The test runs the history.

**Statement.** Unchanged.
