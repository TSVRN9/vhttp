# The statement refused a lawful drop (cl-quicens2, 2026-12-24)

- **Defect**: `master::passed_over` had no case for a packet that a full record of received numbers cannot take. The server holds 32 ranges; while the lowest has an ack-eliciting packet no ACK has told of, it drops
  fresh packets until the ACK leaves. RFC 9000 §13.2.1 has that packet acknowledged at least once, and §12.3 lets the record be limited, so the history is lawful, and `all_opened` refused it. It also read the record as
  it stood before the datagram, though the packets in front in the same datagram can fill it.
- **Escape**: `received_ok` is an open conjunct, so no proof met the case; `RecvPns::grew_by` said nothing of the duplicate verdicts once the record was full.
- **Class**: C6, a state that no statement covers.
- **Fix**: `full_record` in `passed_over`, by its reason: 32 separate runs opened, and either the number lies below them or the lowest holds the named packet that no ACK frame has. `grew_by` states every verdict of a full
  record, and `lemma_held_why` gives the runs and the packet.
- **Catch**: `critic/acks.rs`: `lemma_acked_record_drops_rejects` (everything acknowledged, and still dropped), `lemma_filled_behind_drops_rejects` (the record was filled only by packets behind the dropped one) and `lemma_short_record_drops_rejects`.
- **Found in review**: the first form of the excuse was too wide. It took any 32 runs, so a server that let a packet go without its ACK (`forgotten`, no ACK owed any more) could name it for ever and drop every later packet; and any
  moment of the turn, so a record that a packet in front had made room in still counted as full. Now the packet that waits is not `forgotten`, and the moment is the packet's own turn (`in_order_at`): `lemma_acked_record_drops_rejects`
  and `lemma_room_again_drops_rejects`.
- **The server too (row gate-acks-full, cl-quicens3)**: a held record refused every fresh number, also one next to a run it keeps. That one lengthens a run or joins two, so to take it forgets nothing, and §13.2.1 is no reason to
  drop it. `is_duplicate` refuses, of a held record, only a number that would begin a run; `full_record` excuses no other (`new_run`, `lemma_joining_number_drops_rejects`), and `unreported_never_dropped` (tests/ack_track.rs), which
  had pinned the old refusal, asks for the new answer. Why it stood: `add_range` was proved from "nothing is taken while held", which is more than it needs.
- **Evidence**: those lemmas, and `ack_runs.rs`. Not shown: that the server's own lives meet the clause (row cl-quicens2).
