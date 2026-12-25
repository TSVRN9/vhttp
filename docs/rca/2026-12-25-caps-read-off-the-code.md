# Byte caps read off the code were too low (2026-12-25, cl-m2)

- **Defect**: three caps of `quic::api_spec::mem_ask` were under what the code may ask. `m_c_transmit` was 32 KiB, and three packets are each
  serialized up to five times into a scratch buffer to learn their length: 144 KiB. `m_c_write(n)` was 8 KiB and 4 n, and a
  stream's first write makes its whole queue: 40 KiB and 4 n; `crypto_write` stood on the same cap: 144 KiB and 4 n. In the first
  clauses of streams/poll the growth of the frame list and the scratch buffer were missing too, and `place` measured a frame of "at most
  54 bytes" where the lemma beside it says 58. `TURN_MEM` was 749 MiB for 919.
- **Escape**: the caps were read off the code and compared with a run's count. A run measures one path (14,239 bytes for a datagram), and no
  exec fn ensured a cap, so nothing could contradict the number.
- **Class**: C1 (a statement beyond its evidence). It was on phase-cl branches only, and docs/areas/cl-mem0.md said that no fn ensures a cap.
- **Catch**: an ensures. `poll_transmit_b` ensures `m_c_transmit()` from its callees' clauses, 212 fns deep in M2's files, so a cap under their
  sum does not verify. The numbers that a caller reported for a fn without a `Budget` (`start`, `place`, `m_closing`) are sums of
  clauses now, and a frame is charged by the length its lemma proves.
- **Left**: the size in a report beside a buffer is for review (row mem-ask-sites). `m_c_write` and the caps above quic are proved by the briefs
  that own them (row mem-turn-peak).
- **Evidence**: with `m_c_transmit` at 0x8000, `poll_transmit_b` does not verify.
