# `master::spent` excused silence at half the unacknowledged 1-RTT numbers

**What.** The arm of `spent` for RFC 9000 §17.1 was `sent_since_ack + 1 >= 2^31`, with or without an acknowledgment. Before one, §17.1 has the
full number sent, and four bytes hold every number below 2^32. So a server that fell silent after 2^31 - 1 unacknowledged packets was excused
though it could still number them. The server never did: `pn_len_ok` fails there only at 2^32.

**Why.** The limit of the acknowledged case (a range twice the distance, so 2^31) was applied to the case with no acknowledgment, which has no
distance to double. No critic lemma stood at that boundary.

**Fix.** The arm asks for 2^32 while nothing is acknowledged; `critic/spent.rs::lemma_unacked_numbers_left_rejects` refuses the near case.

**Class.** An arm of an excuse that stands for a formula of the server's (`pn_len_ok`) gets a critic lemma at each of the formula's cases.
