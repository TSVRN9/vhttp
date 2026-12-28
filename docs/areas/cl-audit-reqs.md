# Area cl-audit-reqs: requirements.md and the citations against the RFC text

RFC 9000, 9001, 9002, 9114 and 9204, rfc-editor.org, read 2026-12-28.

- MUSTs missing from the list: none. The MUST count of every section matches its row.
- Rows that said less: RFC 9000 §3.3 (RESET_STREAM uncited), §4.4 (`Streams::gc` did not say the parts were terminal; it
  does now), §8.1.3 (cited `token_validates`, which validates nothing), §9.4 (the reset on validation is per frame only:
  `open:11`, carryover dq-94-reset).
- Exceptions of these five RFCs: no reason found stale, judged mostly from the reason's text.
- Not done: the `ensures` were compared by hand and selectively, on rows that cite a narrow fn for a rule about the whole
  connection. The HTTP/3 and QPACK rows had a lighter look than the QUIC ones.
