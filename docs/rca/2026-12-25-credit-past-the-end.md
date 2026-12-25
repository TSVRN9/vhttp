# Credit was owed for bytes past the end of a stream, and past the largest limit there is (MM-155, MM-156, cl-owes3, 2026-12-25)

Found by cl-owes3, lifting `Duty::Data` and `Duty::StreamData` to the lives.

- **Defect**, by clause:
  1. `owes_data` (MM-155) compared the credit given with `high_all`, the largest offsets seen. A client that sends bytes past a stream's final size breaks RFC 9000 §4.5, and a server may ignore such bytes on a stream it is done with.
     They use no credit: "the final size is the amount of flow control credit that is consumed by a stream". So the statement had the client out of credit while it was not, and refused a server that rightly raised no limit.
  2. `owes_data` and `owes_stream_data` (MM-156) asked for a larger limit also at 2^62-1, the largest number a frame can say (§16). No server can give one.
- **Escape**: `asleep_ok` was an open clause for credit, so no proof of ours met either. `owes_streams` had its own guard (2^60) from the start; the other two were not read against it.
- **Class**: C6, a clause stricter than the RFC.
- **Fix**: `owes_data` speaks of a client that sent nothing past the end of a stream; both speak of limits below `VARINT_MAX`.
- **Catch**: both duties are `master::lifted`: the server ensures them of its own lives (`home_streams::lemma_data_kept`, `lemma_windows_kept`), so a clause it cannot keep does not verify. The critic still refuses a server that waits
  with the client's credit used up (`critic/rests.rs`: `lemma_waited_creditless_rejects`, `lemma_waited_windowless_rejects`; `critic/debt.rs`: `lemma_uni_credit_never_rejects`).
