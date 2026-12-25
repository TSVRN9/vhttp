# A lawful close was refused for a violation the server had not read (MM-155, cl-causes, 2026-12-25)

- **Defect**: `reason_ok` (D1) asked that a close sent once the client had broken a rule carry the code of a violation. An act of a life is a whole packet, and TLS and HTTP/3 take their bytes after it. So a packet with CRYPTO data past our buffer, for
  which a server MAY close (RFC 9000 §7.5), and behind it a frame that breaks a rule, was closed lawfully by a server that stops at the first, and refused. The same for a violation in the next packet of the datagram, in what TLS is
  given, or in what HTTP/3 reads.
- **Escape**: `closes_known`, the proved part, left the conjunct out and named the row mm-close-milder; the row had the history and asked for a ruling on frames of the last packet alone.
- **Class**: C6. The clause judged a server by all that had come, where the RFC judges what an endpoint detects: §11 has no order among the errors of one datagram, and nothing has an endpoint read on behind the one it closes for.
- **Fix**: `not_milder`: the code is that of a violation, or the server closed at once (`closed_promptly`): at some moment nothing had to end the connection, and all it took in after that is of one datagram, with no reading of the clock before it.
  A close that was sent is repeated as it was (§10.2.1).
- **Catch**: `closes_timely`, now in `accounts_proved`, is what the ideal clause says of every close, so nothing of the conjunct is left open. Proof: quictls `ended_still.rs` (a connection that has ended logs nothing), shell `timely.rs`.
- **Evidence**: `critic/timely.rs`: `lemma_unread_violation_rejects` (the history, accepted now), `lemma_violation_passed_rejects` (a packet refused, the clock read, another taken in, then a milder code: refused).
