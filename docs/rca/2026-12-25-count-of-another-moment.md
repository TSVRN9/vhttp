# Three clauses on loss recovery counted by another list than the RFC, and refused our server (MM-140 to MM-142, cl-stmt, 2026-12-25)

Found by cl-recacts, which proved what recovery's acts are of our own lives and could not prove `act_ok` of them.

- **Defect**, by clause, with the lawful history it refused:
  1. `Counted` with `grow` (MM-140) asked for a burst at its limit by `burst(.., false)`, which starts again at every loss and leaves out the datagrams of a probe. The burst limit is the connection's own (RFC 9002 §7.7), and it may
     count those (ours counts all but the one probe a space owes). A probe's datagram brings the burst to its limit, the connection stops, and an acknowledgment then may grow the window (§7.8: a sender held back by pacing is not application limited).
  2. `Pto` (MM-141) asked that the amplification limit let a probe go by `bytes_from`, the datagrams whose connection ID the client may use by now. The limit itself counts every datagram that is the connection's (`bytes_for`,
     RFC 9000 §8.1). A datagram to an ID that was drawn and not told yet makes room, and the timeout may expire.
  3. `Persist` (MM-142) was refused if one was counted since both packets were lost. One datagram can bring two ACK frames, each with a lot of losses that shows persistent congestion. RFC 9002 B.8 judges the lots one after the other;
     both were declared before the first was judged.
- **Escape**: `act_ok` is an open conjunct of `accounts`, so no proof met these histories. Its critics refute bad histories; none asked that a lawful one is let through.
- **Class**: C6, and one shape three times: the RFC bounds a quantity, the statement has a second fold for it, written for an excuse (where too small is the strict side), and a clause reads the wrong one of the two.
- **Fix**: `window_met` (`burst_most`) in the `Counted` arm; `probe_let` (`bytes_for`) in the `Pto` arm, and `shut_in` is gone; `lasts_anew`: the two packets were counted, and no `Persist` came since both were (`persist_new`).
- **Catch**: a proof. `critic::decided::lemma_life_used` and `lemma_life_let` now take the clauses proved of our own lives (`grows_met`, `probes_let`) from `act_ok` as they stand, so a second fold for the same quantity in either place
  fails there.
- **Evidence**: `critic/lawful.rs` has each history accepted (`lemma_probe_no_burst_rejects`, `lemma_pto_told_ids_rejects`, `lemma_persist_by_losses_rejects`), and each breach refused (`critic::fixed::lemma_unused_window_rejects`,
  `lemma_pto_no_room_rejects`, `lemma_persist_twice_rejects`). Not proved: that no `Persist` of our own server comes twice for the same packets (row mm-persist-anew).
