# A close that goes where the connection was, was refused (MM-210, cl-paths, 2026-12-27)

- **Defect**: `master::sent_allowed` had every datagram that is no probe go to `current_path`, the address of the client's highest-numbered non-probing packet. Two lawful servers do not. (1) A packet from a new address has a frame in error: the server
  closes for it, does not follow the client, and the close goes to the address the connection was at. (2) A connection ended itself while its client's new address was not validated, and the close waits (`amp_ok`, say). The validation fails, the
  connection goes back to the address validated last, and the close goes there. No act told of it: `Act::Path` and `Act::Lapsed` are of connections that go on.
- **Escape**: the clause was written for a connection that goes on, and its critic (`clauses::lemma_off_path_rejects`) sent data. The slip was an open row (mm-rec-paths: "where such a close goes") and not yet known to refuse a lawful server; the proof of it met that.
- **Class**: C12: a clause that refuses a lawful server. A server moves "if the recipient permits the migration" (RFC 9000 §9.3); "an endpoint that is closing is not required to process any received frame" (§10.2.1); and it "MUST revert to using the last
  validated peer address when validation of a new peer address fails" (§9.3.2), closing or not.
- **Fix**: a datagram of closes alone may go elsewhere if no packet was opened or refused since the connection last did other than close (`shut_since`), or if the server waits for an answer from where the acts have the connection and the client showed that it is
  at the other address (`waited_out`). Where it may go at all (an address the client used), and how much (`amp_ok`), stays as it was; data stays on `current_path`.
- **Catch**: `critic::lawful::lemma_close_unfollowed_rejects` and `lemma_close_back_rejects` (what was refused), the breaches `lemma_close_astray_rejects` and `clauses::lemma_off_path_rejects`; and the proof: `sent_on::lemma_whole_on` has the clause of every
  datagram of a run, so a clause that refuses what the server does no longer verifies.
- **Evidence**: by the proof, not by a run that was refused.
