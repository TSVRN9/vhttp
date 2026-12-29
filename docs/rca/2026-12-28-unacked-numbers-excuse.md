# `master::spent` excused silence at half the unacknowledged 1-RTT numbers

**What.** The arm of `spent` for RFC 9000 §17.1 was `sent_since_ack + 1 >= 2^31`, with or without an acknowledgment. Before one, §17.1 has the
full number sent, and four bytes hold every number below 2^32. So a server that fell silent after 2^31 - 1 unacknowledged packets was excused
though it could still number them. The server never did: `pn_len_ok` fails there only at 2^32.

**Why.** The limit of the acknowledged case (a range twice the distance, so 2^31) was applied to the case with no acknowledgment, which has no
distance to double. No critic lemma stood at that boundary.

**Fix.** The arm asks for 2^32 while nothing is acknowledged; `critic/spent.rs::lemma_unacked_numbers_left_rejects` refuses the near case.

**Class.** An arm of an excuse that stands for a formula of the server's (`pn_len_ok`) gets a critic lemma at each of the formula's cases.

## Later (2026-12-29): the ruling was wrong

It was made against a row that was out of date. `quic::pn::pn_len_ok` asks `pow2(8n) >= 2 * (full + 1)` before any acknowledgment (Appendix A.2
doubles there too), so quic and `packet_allowed` stop at 2^31. With 2^32 in `spent`, a server between the two would be owed a packet that it may
not send. `phase-srv-int` has 2^31 (`master::untold`, `docs/rca/2026-12-27-ids-and-numbers-refused.md`); the merge takes it, and
`lemma_unacked_numbers_left_rejects` is gone.
