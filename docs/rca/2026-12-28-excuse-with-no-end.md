# Two excuses to wait that nothing ended (2026-12-28)

- **Defect**: in the statement; the server did neither. `master::asleep_ok` lets a server keep a stream's new bytes back while an acknowledgement or a loss is to come.
  1. MM-200: `on_way` asked for a packet not `missing`. A packet declared lost and acknowledged afterwards is not missing (RFC 9000 §13.3), and has no `Acked` act either. Its bytes were on their way for ever, though nothing
     more can come of that packet: `short_run`, `gap_run` and `queue_out` then excused a stalled stream. The twin: `stream_over` asked for the `Acked` act, so a stream whose end was acknowledged late was never over, and its credit was never owed (§4.6).
  2. MM-201: `rests::unfunded` took fewer than `FLOOR` (256) bytes of the connection's credit for none. Eleven streams with bytes to send, each excused by the ten others, could wait for ever with nothing in flight.
- **Escape**: "not to be sent again" (`carried_by`) and "still in flight" (`flies_with`) are two questions, and `on_way` used the word for the first. For 2, `critic::held::lemma_unsent_answers_excuse_none_rejects` assumed
  `!unfunded`: the premise was the negation of the excuse, which the rule of docs/rca/2026-12-27-statement-refused-lawful-waits.md forbids.
- **Class**: C12, the statement laxer than the RFC: an excuse that no event ends.
- **Fix**: `on_way` asks `flies_with`. `stream_over` asks `they_have`: an ACK in time, or a late one while no copy sent again is in flight (ours sends such bytes again, and lets the stream go when the copy's fate is known).
  `unfunded` asks that the credit be used up, or that a stream be `stuck`, which rests on bytes in flight. The server needed no change: below `FLOOR` it sends short pieces while each stream with new bytes has a place for one (`streams::poll::new_goes`).
- **Catch**: `critic::late_ack::lemma_nothing_to_come_rejects`: nothing of a stream in flight and credit left refuses any sleep on a new byte. Its premises are facts of the run only, so another excuse with no end, of any kind in `held_up`, fails it.
- **Evidence**: `lemma_late_ack_on_way_rejects` shows the old `on_way` true of the history it refuses; `lemma_last_credit_excuses_rejects` is the case of 1 to 255 bytes; `lemma_late_end_never_over_rejects` is the streams' credit.
