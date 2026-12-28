# The reset's clause let a closing connection keep sending (cl-hunt-tls2, 2026-12-28)

Found by reading `conn_step_on_reset_candidate` against RFC 9000 §10.3.1. The code was right; the statement was not.

- **Defect**: §10.3.1 asks, of any connection given one of its Stateless Reset tokens, to "enter the draining period and not send any further packets". The clause asked for Draining of an Open connection only, and of the others just
  that they not be Open afterwards. A server that left a Closing connection as it was, and went on sending its CONNECTION_CLOSE, met it.
- **Escape**: the clause was written from the case the reset is usually thought of (a live connection) and then proved, so nothing asked about the other phases. `drain_on_reset` does drain a Closing one (`enter_draining`), which is
  why no test saw anything.
- **Class**: C6. A MUST that names no state, stated for one state. Checked the other transitions of `conn_step`: the peer's CONNECTION_CLOSE while closing is a MAY (§10.2.2), and the AEAD limits close only what is open. No other case.
- **Fix**: `Connection::on_reset_candidate`, its body, `drain_on_reset` and so `conn_step_on_reset_candidate` ask Draining of an Open and of a Closing connection. No code changed.
- **Catch**: `quic::rfc_resets::lemma_closing_reset_rejects` (Closing kept, with a matching token, is refused); `quictls::resets::lemma_reset_drained` says it of the server's call.
