# Before the first acknowledgment the packet number length covered half of what Appendix A.2 asks (RFC 9000 §17.1, A.2, 2026-12-25)

- **Defect**: `pn_fits` let a packet out with 4 bytes of packet number while its number was below 2^32 and nothing was acknowledged. Appendix
  A.2 doubles the `full_pn + 1` unacknowledged there too, so 4 bytes reach to 2^31 only. And a connection whose client named a packet (the ACK
  frame read, but the connection closed before loss recovery took it) could send a number that §17.1 no longer allows 4 bytes for.
- **Escape**: `pn_len_ok` said the prose's "full packet number" for that case and cited A.2 above it, without the doubling. The clause over the
  life (`packet_allowed`) goes by the ACK frames received, the code by those loss recovery took; no proof had to join the two.
- **Class**: a transcription that takes the weaker of two RFC texts it cites.
- **Fix**: `pn_len_ok(full, None, n)` is `2^(8n) >= 2 * (full + 1)`; `pn_fits` compares `2 * (full - la)`, with 0 for none, and has one secret
  flag and one mask less.
- **Catch**: `sent_from::lemma_numbered`, of every packet a life sent: the length is right by the ACK frames the life received.
- **Evidence**: `tests/pn.rs::pn_len_boundary` had the old limit in it.
- **The class, looked for**: `pn.rs`'s other clauses cite one text each.
