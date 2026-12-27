# The old read keys could go before the client had used the new ones (C6)

**Defect.** `master::tries_gen` owed the keys before the newest generation `n` until three PTOs after the first packet of `n`, sent or received. A server that updates its
keys itself, hears nothing under the new ones for three PTOs, drops the old ones and then passes over every packet of a client that never heard of the
update met `all_opened`. RFC 9001 §6.1: "An endpoint MUST retain old keys until it has successfully unprotected a packet sent using the new keys." Our server keeps
them (`kp_prev_due`: `first_rx is Some`); the statement did not say so. Found by reading the clause against both sections.

**Escape.** The clause was loosened for MM-45 with §6.5's "no more than three times the PTO after having received a packet protected using the new keys". That
sentence has a condition, a packet received, and the cure dropped it. The critic written with it, `lemma_old_keys_kept_longer_rejects`, had `gen_got(a) <=
gen_sent(a)` in its premise: it proved the breach as a feature.

**Class.** C6 (a statement that a bad server meets): a time limit applied before the event it counts from.

**Fix.** While `gen_got(a) < n` the older keys are owed without a limit; the three PTOs count only once a packet of `n` was opened.

**Catch.** `critic::drops::lemma_old_keys_dropped_unanswered_rejects`; the lemma of MM-45 keeps only its lawful half (`gen_got(a) == gen_sent(a)`). The other clauses of master/ with a
limit in PTOs (`end_at`, `idle_at`, `given_up`, `lasts_anew`) were read for the same gap: each counts from an act that has to be there.

**Evidence.** Before the fix `lemma_old_keys_kept_longer_rejects` verified with `gen_got(a) < gen_sent(a)`: the history was accepted.
