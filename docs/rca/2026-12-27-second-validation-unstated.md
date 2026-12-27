# The second path validation was no duty (C6)

**Defect.** RFC 9000 §8.2.1: where a PATH_CHALLENGE went in a datagram of less than 1200 bytes, as the amplification limit may ask, "the endpoint MUST perform a second path validation by sending a
PATH_CHALLENGE frame in a datagram of at least 1200 bytes". `master::Duty::Challenge` was owed only for an address not validated (`owes_challenge`) or one left behind (`owes_left`): a server that
validated a path at 40 bytes and stayed on it met the statement. Ours makes the second validation, and once had a bug there (docs/rca/2026-12-22-second-probe.md) that the statement would have let by.

**Escape.** The bug of 2026-12-22 was closed in quic, with a row for the missing `ensures` (dq-second-probe). Nobody asked whether the master statement has the MUST.

**Class.** C6 (a statement that a bad server meets): a MUST with a condition, of which only the unconditional half is a duty.

**Fix.** `owes_wide`, in `Duty::Challenge`: a short challenge to the current address was answered, none of 1200 bytes went there, none is out, and the client sent more from there since.

**Catch.** `critic::debt::lemma_short_validation_enough_rejects`. For the class: an RCA of a bug in quic, quictls or h3 that broke a MUST now also names the clause of master.rs that refuses the bug's history, or the row that
says there is none (docs/rca/README.md, Entry format).

**Evidence.** Before the fix every arm of `debt` for `Duty::Challenge` was false of that history: the address is validated, so not `owes_challenge`, and current, so not `owes_left`.
