# Two lawful closes with AEAD_LIMIT_REACHED had no ground (MM-153, cl-causes, 2026-12-25)

- **Defect**: `may_close` (RFC 9001 §6.6) refused two closes. (1) It counted the packets of datagrams whose connection ID the client may still use (`packets_got`, by `names`). A server also reads a datagram that names an ID retired but still
  held, and its packets fail authentication like any other. (2) For the confidentiality limit it asked that no packet of the last keys was acknowledged. A packet of them can be acknowledged while none under them has come: an update then would drop the
  keys before them, which §6.1 says to retain, so none is possible, and that is what §6.6 names.
- **Escape**: the row mm-close-aead was open, so the clause had not been tried against the server. cl-r9 proved what its counts are and found both.
- **Class**: one count for two rules. An excuse for silence may rest only on what the client was entitled to send (`names`); a limit counts all that was read (`came_for`), as the amplification limit does (MM-104).
- **Fix**: `packets_for` (by `came_for`) in place of `packets_got`, which is gone; `gen_got(a) < gen_sent(a)` as a second way an update is not possible.
- **Catch**: both sides of the clause have a critic lemma, and it is proved of the lives with recovery's acts (`blind_early::lemma_worn`).
- **Evidence**: `critic/drops.rs`: `lemma_acked_unseen_close_rejects` (accepted now), `lemma_update_possible_rejects`, `lemma_integrity_by_history_rejects` (no ground).
