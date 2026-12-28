# A request reset before its data was never answered, and held its stream for ever (cl-hunt-h3, 2026-12-28)

- **Defect**: `on_stream_reset` on a request stream h3 held no entry for did nothing. A peer's RESET_STREAM that arrives
  before any of the stream's data (the client cancels and its STREAM frame is lost or late) left our sending part in
  "Ready" for ever, so the stream was never released and MAX_STREAMS never gave its credit back. After 100 such resets
  the connection could carry no further request. RFC 9114 §4.1 says the server SHOULD abort its response stream with
  H3_REQUEST_INCOMPLETE.
- **Escape**: the contract said so. `reset_outs(id, None)` was empty, read as "a request already dropped", and the case
  "never seen" shares that value. The proofs of stream release start from streams h3 tracks.
- **Class**: a state with two meanings (absent: finished or never opened), specified for one.
- **Catch**: `reset_outs(id, None)` is now the RESET_STREAM, so `on_stream_reset` on an unknown request stream must emit
  it. Absent can only mean never seen there: an entry is dropped only once its FIN was seen (ruling H34F-R16), and quic
  reports no reset after the FIN (`recv_reset` in "Data Recvd" and terminal states).
- **Fix**: `reset_req_b` resets our sending part with H3_REQUEST_INCOMPLETE when it finds no entry.
- **Evidence**: test `reset_before_data_releases_streams` (quic h3_server_g.rs): 400 streams reset this way got 0
  RESET_STREAMs and no credit before the fix.
