# Two excuses that a server had for nothing (C12)

**Defect.** (1) `master::unfunded`, under `ten_busy`, counted a stream with bytes never sent as out of the client's credit whenever the connection had less than a full piece (256 bytes) of it left.
That holds of every stream at once, so ten excused an eleventh, and each other, with nothing on its way and credit to send into: the server could sleep for ever while the client, which need
give no more credit before it has those bytes, waited too. The same count excused `Reply`, `Reset` and MAX_STREAMS (`all_busy`). (2) `master::lapsed` let off every duty of a connection that
had a reason it may close for (`may_close`, which includes a stop asked of the server) and no room to send a datagram at that wait, though its own later acts showed that it had not closed.
RFC 9000 §4.1, §13 (a wait to collect frames is short) and §10.2. Both found by reading; our server does neither.

**Escape.** (1) The fix of the eleven-streams hole (`2026-12-27-statement-refused-lawful-waits.md`) asked for bytes in flight "or unsent for want of credit" and took "want" from the sending rule
(`FLOOR`), which has a second half: below it quic still sends into a free slot, and waits only behind a stream whose short pieces are in flight. The critic's premise was `!unfunded`, so again
it assumed the excuse away. (2) The clause reads a permission ("may close") as if it had been used.

**Class.** C12: the statement laxer than the RFC, (1) an excuse that others' excuses make, (2) an excuse for what the server might have done.

**Fix.** (1) `unfunded`: the credit is gone, or less than a piece is left and some stream is `stuck` behind its short pieces, one of them on its way. quic's `uncredited` and `unpaid` say the
same (`lemma_holder_uncredited`). (2) `lapsed`'s third arm asks `!works_on`.

**Catch.** `critic::held::lemma_starved_excuse_each_other_rejects` (premises: nothing on its way, some credit), `critic::silences::lemma_goes_on_after_may_close_rejects`. For the class: the skill
theorem-clauses asks to try each excuse about a resource with a little of it left, not only all or none.

**Evidence.** Before the fix `lemma_starved_excuse_each_other` verified, with `held_up` and `!able` as its ensures (commit "critic: ten unsent streams excuse an eleventh ...").

**Statement.** `master::asleep_ok`. `moves::lives_asleep`, the premise that asks it of our lives, is unproved, so no proof says our server meets the narrower clause; quic's side of (1) is proved.
