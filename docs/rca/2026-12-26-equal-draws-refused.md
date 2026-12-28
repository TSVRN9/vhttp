# Two draws that gave the same challenge data were refused (cl-actok, 2026-12-26)

- **Defect**: `master::frame_ok` let a PATH_CHALLENGE go only if no frame of the life with the same eight bytes went before. The data is random (RFC 9000 §8.2.1), so two draws may give the same bytes (one in 2^64), and a server that draws anew for each
  challenge, as ours does, then broke the clause. No proof could derive it: nothing in the model says that two draws differ.
- **Escape**: the clause was read as "a different payload each time" (§13.3) and written over the bytes; that the bytes come from outside was not weighed. No lemma derived it for a life.
- **Class**: C12: a clause that refuses a lawful server. A clause on the *values* of random draws is false of every lawful server; it must be on the draws: where each was drawn, and for what.
- **Fix**: `asks_anew`: fewer challenges with the same data went to the address before than were drawn for it, each draw at a place of its own (`draws_for`, by `Life::chals`). With draws that differ this is the old clause.
- **Catch**: a proof: `asks::lemma_dgrams_asked` derives it for every datagram of every life, from quic's `chals_by::lemma_poll_asks` (a challenge started is sent at most once) and `challenged.rs` (no two were drawn at one place).
- **Evidence**: `critic::clauses::lemma_challenge_again_rejects` still refuses a challenge sent twice whose data was drawn once; that the lawful server is accepted is proved of our own (`asks::lemma_dgrams_asked`).
