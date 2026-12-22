# A client that never finishes the handshake kept its slot (aud-F2, 2026-12-22)

- **Defect**: an Open connection ended without a peer's close only by the idle timeout, and every processed packet
  restarts that timer (RFC 9000 §10.1), Initials included. Initial keys are public, so one 1200-byte ClientHello and
  then one PING-only Initial every 29 s, from an address the client need not own, held a slot forever. About 3.4 such
  datagrams a second fill `MAX_CONNS`; the server then drops every new client.
- **Escape**: `next_timeout_ok` and `conn_step_on_timeout` were proved against the terms they named (idle, ACK, loss,
  path), and no `ensures` said that an unfinished handshake ends. The audit read `open_timeout` for a missing term; no
  gate could. The shell's comment gave a finite hold time ("up to 55.6 min") that nothing proved.
- **Class**: C10, unauthenticated resource exhaustion: a slot whose lifetime the unauthenticated peer extends.
- **Catch**: the deadline is a field, `Connection::hs_dl`, equal to `hs_deadline` (10 s, ruling CONN-IF2-R6) of the accept
  time (`accept_ensures`). It is part of `SpecConn`, so the generated frame of every other operation says it is kept: a
  refresh fails that operation's proof. `timers_cover` makes `next_timeout` no later than it while the handshake is
  unfinished, and `timed_out` closes the connection at it.
- **Fix**: `open_timeout` takes the deadline as one more term, and `timeout_phase` closes at it as at the idle timeout,
  silently (nothing sent, so a spoofed Initial draws nothing more). RFC 9000 §10.1 leaves the idle timeout to each
  endpoint and requires no handshake deadline; quic-go uses the same 10 s, and ngtcp2 has `handshake_timeout`.
- **Evidence**: `initial_pings_do_not_outlive_the_handshake_deadline` (crates/quic/tests/hs_deadline.rs) sends the PINGs.
  Before the fix the connection was still open 60 s after accept, which also settles the audit's untraced step: a
  PING-only Initial is accepted. `completed_handshake_outlives_the_deadline` is the control. Mutants HSDL-M1 (no close at
  the deadline), HSDL-M2 (no timer for it), HSDL-M3 (every packet refreshes it) and HSDL-M4 (the shell sets the
  slot's timer past it).
