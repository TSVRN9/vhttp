# Deleting `build_flight` deleted the only citations of 15 MUSTs (C4)

- **Defect**: 47f0d903 deleted tls's `build_flight`, which nothing shipped called. Its comments held the only `//=` citations of 15 RFC 8446
  MUSTs (appendix C.5; sections 2, 4.1.3, 4.3.1, 4.4.2, 4.4.3 and 7.4.2). The shipped flight (`flight_s.rs`) meets them, but no longer said so, and
  `scripts/duvet.sh` failed on the branch offered (e2e1d133). No code or contract changed; the reviewer found it.
- **Escape**: `scripts/prepush.sh`, the check run before an offer, did not run `duvet.sh`. It was green, so the offer said green.
- **Class**: C4, a gate that is not wired where the claim is made. For duvet: a citation lives in the text of one fn, and proofs do not read it.
- **Catch**: `prepush.sh` runs `duvet.sh` (abaf6df2), as `ready.sh` does. `duvet.sh` compares the open MUSTs with `tools/duvet-open.txt`, so a citation
  that goes with its fn is named by section and number.
- **Fix**: each citation and exception stands in the shipped fn that meets it: `flight_kx_b`, `flight_mid_b`, `flight_tail_b`, `flight_rest_b`,
  `flight_events_b` (77c69df4). None went to `tools/duvet-open.txt`.
- **Limits**: duvet checks that a citation exists and quotes the RFC, not that the fn beside it does what the quote says.
- **Evidence**: `scripts/duvet.sh` at exit 1 on e2e1d133, naming the 15, and at exit 0 on f4b597bd (14 open).
