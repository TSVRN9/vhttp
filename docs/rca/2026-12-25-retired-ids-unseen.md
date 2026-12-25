# A lawful close with CONNECTION_ID_LIMIT_ERROR had no ground (MM-154, cl-causes, 2026-12-25)

- **Defect**: `may_close` (RFC 9000 §5.1.2) counted, of the IDs to be retired, only those whose own NEW_CONNECTION_ID frame had come. Sequence numbers go up by 1 (§5.1.1), so a Retire Prior To of 17 tells us of 17 issued IDs, and each needs a
  RETIRE_CONNECTION_ID. A client whose first frame to arrive says that had one ID in need of retirement by the clause and 17 by the RFC; the server closes, and the clause refused that.
- **Escape**: the row mm-close-ids was open, and the difference stood in it as a question of counting for a ruling. The ruling: the RFC's count.
- **Class**: a quantity of the RFC (IDs issued) read as what the server saw of it (frames received).
- **Fix**: `told_seqs`: every number below a Retire Prior To received.
- **Catch**: `lemma_retired_unseen_rejects`. The proof now rests on `rets_told` (quic `rfc_cids.rs`): each RETIRE_CONNECTION_ID sent is of an ID told to be retired, so `broken`'s count of the active IDs is quic's, and the arm that stood in for it is gone.
- **Evidence**: `critic/drops.rs`: `lemma_retired_unseen_rejects` (accepted now, and the old count is at most 16 there), `lemma_no_retirement_limit_rejects`.
- **Left**: the server counts a retirement as outstanding until loss recovery's queue has reported its acknowledgment, which can be later than the ACK (row mm-close-ids).
