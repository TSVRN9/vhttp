# The statement refused drops and silences that RFC 9000 allows (MM-136 to MM-139, cl-quicens3, 2026-12-24)

Found by asking, of each reason quic drops a packet for (`refusals.rs`, `dropped_for`) and each way a datagram is routed (`rfc_route`), whether
`received_ok` allows it. Ours does each of them, so `received_ok` could not have been proved of it.

- **Defect**, by clause, with the lawful history it refused:
  1. `forgotten` (MM-136) read the runs of packet numbers as they are now. A record that held 32 runs raises the least number it keeps (§12.3), and that
     stays when a late packet joins two of the runs above it. A replay below it was then owed an opening.
  2. The clauses on Version Negotiation, Stateless Reset and a new connection (MM-137) owed an answer to every datagram that names no
     connection. One that ends in a token the client gave a connection there is a Stateless Reset, "whatever its header" (§10.3), and is not answered.
  3. `opens_conn` (MM-138) counted an ID as free that a connection had drawn and not told its client yet. An Initial that hits it is that connection's.
  4. `all_opened` and `errors_seen` (MM-139) owed the opening of a packet to another ID than its datagram's first (§12.2, "SHOULD ignore"), to an ID
     the client retired (§5.1.2), of a Handshake packet to the ID the client chose itself (§7.2), and of a packet whose keys a packet before it in
     the datagram made the server discard (RFC 9001 §4.9).
- And one that accepted too much: `opened_before` let what a later datagram of the turn did excuse the drop of an earlier one's packet.
- The first fix of `forgotten` was too wide in one place: it also ended the duty to acknowledge (`unacked`) a number opened only after the runs above it had joined to fewer. Ours takes such a number and owes its ACK. The duty now ends
  by `let_go`: opened, and then or later below 32 runs (`lemma_opened_after_unacked_rejects`).
- **Escape**: `received_ok` is an open conjunct, so no proof met these cases. The critics refute bad histories; none asks that a lawful one is let through.
- **Class**: C6, a state that no statement covers.
- **Fix**: `below_runs` after any prefix of the acts; `ends_in_token`, bound to a connection that is there and to an ID in use (`is_reset_to`); `issued_id` in
  `opens_conn`, as the reset's clause has it; `misplaced` in `passed_over`, read after the packets that came before.
- **Catch**: the reasons of quic are now a theorem (`refusals::lemma_dropped_why`), so a reason the statement lacks fails the lift. Critics, each way:
  `lemma_minimum_falls_rejects`, `lemma_kept_number_forgotten_rejects` (acks.rs); `lemma_reset_reply_owed_rejects`, `lemma_other_tail_rejects`,
  `lemma_drawn_id_free_rejects` (caused.rs); `lemma_misplaced_owed_rejects`, `lemma_misplaced_later_rejects` (drops.rs).
- **Evidence**: those lemmas. Not shown: that the server's own lives meet the clauses (row cl-quicens2).
