# How long old read keys are owed was read off the acts alone, and for any number (row e4-gen-tried, MM-196)

**Defect.** Ghost only. `master::tries_gen` had a server try the read keys of generation `n - 1` until a packet of `n` was an act, and those of `n` always. A packet of the client's
next update whose keys open it, and which the server then drops for a lawful reason (`passed_over`: a retired ID, a full record), is no act. Our server has unprotected it and starts
its three PTOs there (`kp_rx_step`), so the statement would have refused it for a packet under the older keys after those. It asked for the older keys on a number above one
of the newer keys, too, where RFC 9001 §6.5 has the server take the newer; and for `n - 1` when the client was at `n + 1`, three sets with the current ones, which §6.3 calls not essential.
It let one server too many pass: three PTOs counted from its own update let it drop the old keys as the first packet under the new ones came, against §6.1's "for some time after".

**Escape.** `all_opened` is not proved yet, and nobody had tried the clause against `kp_prev_due`, `first_rx` and `key_sel` term by term. `gen_got` counts packets opened as acts, which reads
like the RFC's "successfully unprotected" and is less.

**Class.** C6. "A packet with X opened" is not "X was processed" (skill theorem-clauses), here the other way round: a packet that was unprotected need not be an act.

**Fix.** `still_tried`: the keys of `g` are owed until a packet of `g + 1` came (`shows`: it opens under those keys, whether or not it is an act), then for three PTOs from there
(`keys_over`), on numbers below all of those; and not once the client is at `g + 2`.

**Catch.** In `critic::drops`: `lemma_unopened_update_ignored_rejects`, `lemma_number_past_update_rejects` and `lemma_two_updates_back_rejects` show the old rule (`tried_by_acts`) asking and the new one not;
`lemma_old_keys_dropped_early_rejects` refuses the server that drops the keys inside the three PTOs, `lemma_old_keys_dropped_unanswered_rejects` the one that drops them with nothing newer come.
`lemma_asked_keys_deaf_rejects` ties the clause to what is proved of our server (`heard_out::each_answered`) while nothing newer came.

**Left.** That our server meets it once a newer packet came: row e4-gen-tried.
