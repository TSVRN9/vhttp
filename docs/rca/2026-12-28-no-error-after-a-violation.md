# 2026-12-28: a server could answer a violation with H3_NO_ERROR (row mm-close-late)

**Defect.** `master::not_milder` asked of a close that was not a violation's code that nothing had been taken in since the clock was read after
the violation. A server that read a violation, was asked to stop and only then closed with H3_NO_ERROR met it. No bug of the server: it closes
in the unit that takes the violation in, and only its stop step closes with that code, on a connection that was open.

**Escape.** H3_NO_ERROR has a ground of its own (`may_close`: asked to stop, GOAWAY written), so `close_ok` accepted it, and the clause on
lateness said nothing of which code it was.

**Class.** A code that has a ground of its own stands in for the code of an error.

**Catch.** `master::closes_quiet`, part of `closes_timely`: a life that says H3_NO_ERROR had, after a clock read that followed the request to
stop, a moment with nothing to end the connection. Proved of the server over its runs (`hushed::lemma_lift_quiet`, from
`closed_h3::lemma_quiet_step`: only a stopping server's step closes with the code, from an open connection; h3 `lemma_req_loud`,
`lemma_uni_loud`: no bytes give it).

**Statement.** Refused: `critic::timely::lemma_quiet_after_violation_rejects`. Accepted, for no statement can tell it from the lawful server: a
violation that arrives once the server has closed the connection, before the close goes out. Not judged: an application close in an Initial or
Handshake packet, which says APPLICATION_ERROR whatever its code (RFC 9000 §10.2.3).

**Evidence.** The critic above.
