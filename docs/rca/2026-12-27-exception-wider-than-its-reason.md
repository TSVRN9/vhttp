# Two exceptions wider than their reason (C6)

**Defect.** (1) `master::packet_allowed` lets a close go out with an ID that the client took back. The arm asked for any ID of the client's (`theirs`) and so let go
of §9.5's rule as well: a close to a second address with the ID of the first was accepted (MM-191). RFC 9000 §9.5: "an endpoint MUST NOT reuse a connection ID when sending
to more than one destination address". (2) `Duty::Reply` excuses a request that ended in a stream error (MM-160), but `act_ok` still took a `Reply` to it, and with the end of that response sent
`owes_reset` owes nothing: a malformed request answered as a good one, for good (MM-193, RFC 9114 §4.1.2). Our server does neither (quic `cid_reuse_ok`, `v_dcid_held`; h3
resets the stream as it finds the error). Found by reading.

**Escape.** (1) `cid_for` holds two rules, not retired and not elsewhere. The exception was for the first and was written as "or", over both. (2) The duty and the act were read apart:
the duty was loosened and nobody asked whether the act beside it had become a breach.

**Class.** C6 (a statement that a bad server meets): an exception wider than its reason.

**Fix.** The address rule is a spec fn of its own, `id_goes`, that both arms name. `error_known` refuses the response once a clock read lies between the error and it: within one turn a head
may have been answered before the bytes behind it were read.

**Catch.** `critic::paths::lemma_close_links_paths_rejects`, `critic::refusals::lemma_malformed_answered_rejects`, and `lemma_malformed_get_answered_rejects` with a real request. For the class: the skill
theorem-clauses asks of each "or" beside a predicate of several conjuncts which of them the exception is for.

**Evidence.** `lemma_malformed_get_answered_rejects` shows `owed_reply(..) is Some` for that request, which was all that the old arm asked beside `was_replied` and the bytes.
