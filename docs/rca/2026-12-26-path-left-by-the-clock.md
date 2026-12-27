# A connection that goes back to its last validated address by its own timer was refused (MM-210, cl-paths, 2026-12-26)

- **Defect**: `master::current_path` had a connection back at its last validated address the moment three PTOs since the challenge had passed, by the clock of the history and with no act that says so. The server goes back when its timer is
  served: the timer is set by the PTO at the time the challenge left, and another connection's timer may be served first. Between the two moments every datagram, timeout and loss was judged by the wrong path. Also `last_valid` took the
  address whose *first* validation was latest, where RFC 9000 §9.3.2 says "the last validated peer address"; and an answer that came after the wait was over counted as one in time.
- **Escape**: the clause was written with critics for servers that never go back, none for one that goes back a moment later. mm-path-act was open, so no proof met it.
- **Class**: C12: a clause that refuses a lawful server. Here a decision of the server's was inferred from the time instead of being an act: RFC 9000 §8.2.4 recommends a value for the timer and fixes no moment.
- **Fix**: the act `Lapsed { of }`: the server gave up waiting for the answers of these addresses. Not before three PTOs (`lapse_ok`), and it may not sleep past three of the longest (`lapse_by`, in `due_at`). If the connection is on one of them and that one is
  not validated, the very next act is a `Path` to the address validated last, or `Gone` (`left_stranded`, `back_to`): "an endpoint MUST revert to using the last validated peer address when validation of a new peer address fails" (§9.3.2). No clause got
  wider but for the moment: where the clock alone moved the connection, the act now must.
- **Catch**: critics of `critic/lawful.rs`: `lemma_goes_back_rejects` (what was refused), and the breaches `lemma_stays_unanswered_rejects`, `lemma_back_too_far_rejects`, `lemma_lapses_early_rejects`, `lemma_sleeps_past_lapse_rejects`.
- **Evidence**: by reading the server against the clause (`quic::conn::timers`, `shell::server`), not by a run that was refused.
