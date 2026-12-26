# A duplicate in error was owed a close (MM-164, C6)

**Defect.** `master::errors_seen` (E4, D2) had each packet that opens to a connection error end the connection, unless its number was one that the record had forgotten or `passed_over` had a
reason. A client puts two packets with one number into one datagram, the first good, the second in error. RFC 9000 §12.3: "A receiver MUST discard a newly unprotected packet unless it is certain
that it has not processed another packet with the same packet number from the same packet number space." Our server opens the first and discards the second, and the statement refused that run.
`refused_ok` asks that the number was not opened before the datagram came; nobody asked about the datagram itself.

**Escape.** The clause beside it, `all_opened`, has `was_opened` by the turn's end among its outcomes, for there it is the duty done. In `errors_seen` it looked like no answer and was left out. Nothing
of the server was compared with the clause until its proof was tried (`packets_left`): one of the reasons of `excused::turned_away` had no counterpart.

**Class.** C6 (a state that no clause covers, so that a lawful server breaks the statement): an excuse read at the start of the turn, for what the turn itself can bring about.

**Fix.** `errors_seen` takes `was_opened(b, ..)` too, as `all_opened` does. No server gains by it but the one that opened a packet with that very number, in that turn.

**Catch.** `packets_left::lemma_packet_heard` proves both clauses from the server's lives outside named corners; what it cannot prove is listed there, reason by reason, so an excuse of the server that the
master lacks shows as a corner. The other clauses of `received_ok` were read for the same gap: `forgotten(a, ..)` is of the start of the turn, but `passed_over` has `full_record` for the turn itself; `reset_seen` has the packets
opened in the turn.

**Evidence.** `critic::fixed::lemma_twins_judged_rejects`: the old rule refuses the lawful run, the clause takes it. `lemma_error_ignored_rejects`: an error passed over with no packet of its number opened is still refused.
