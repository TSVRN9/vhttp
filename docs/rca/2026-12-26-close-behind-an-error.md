# The statement refused a server that sends its close again (C6)

**Defect.** `master::sent_allowed` said: once the client closed, no close of ours goes out if one went out before (`closed_by_them ==> closed_by_us is None`).
Our server breaks it, and lawfully. A client sends one packet with a frame in error and a CONNECTION_CLOSE behind it. The server closes for the
error at the first of the two frames (RFC 9000 §11) and never comes to the second: it is closing, not draining, and answers what
comes later with its close (§10.2.1). To the statement the packet opened, so the client had closed, and the second datagram was forbidden. Nobody had seen it:
the clause was open (row cl-lift), and `life_ok` could not have been proved.

**Escape.** The clause took "a packet with the client's close opened" for "the server went into the draining state". The two differ for the packet that
ends the connection, whose frames behind the error are not processed. Both accepted histories (`critic/get`, `critic/retried.rs`) have a client that never closes.

**Class.** C6 (a statement that a lawful server breaks).

**Fix.** `after_theirs`: a close goes out again only if it is a transport close for an error (`in_error`: not NO_ERROR, not an application's); too wide, and mended since: docs/rca/2026-12-26-reason-after-the-close.md. The rest of
§10.2.2 stands: a client that closed and broke nothing gets at most one packet.

**Catch.** The clause is now proved of the server's own lives (`theirs_last` in `accounts_proved`, shell/theirs.rs), so a version of it that our server
breaks no longer verifies. It needed one more fact of quic: the client's CONNECTION_CLOSE comes in the last packet a connection processes or in none, and a close of ours is then
for a frame before it (`lawful_at`, `all_judged` in rfc_conn.rs).

**Evidence.** `critic::clauses::lemma_answered_but_once_rejects`: the history above meets the new clause and not the old one. `lemma_drains_aloud_rejects`,
`critic::closes::lemma_after_theirs_rejects` and `lemma_answers_again_rejects`: data after the client's close, and a second close that tells of no error, are still refused.
