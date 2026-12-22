# The burst limit is never reset, so a connection sends 12,000 bytes and stops (2026-12-22)

- **Defect** (open, carryover `rca-burst-never-reset`): `Recovery::burst_sent` grows by every non-probe packet in flight
  and `window_room` leaves `BURST - burst_sent` (12,000 bytes, RFC 9002 §7.7). `RecoveryApi::burst_reset` is documented as
  "an input call (`on_datagram`, `on_timeout`) opens a new burst allowance", and nothing outside `recovery` calls it. The
  limit meant for one burst is a limit on the connection's life. Once it is spent and all is acknowledged, nothing is in
  flight, so no PTO is armed and no probe (exempt from the limit) goes out either: a longer response stops part-way, and
  the client waits for the idle timeout.
- **Escape**: every contract holds. `send_room_spec` states the gate, `rec_step_burst_reset` the reset, and
  `conn_step_poll_transmit` allows None when the window has no room. That the connection makes the call is a sentence in
  a doc comment; no `ensures` of `on_datagram` or `on_timeout` mentions `burst_sent`. `tools/proof_callers.py` lists
  uncalled proof fns, not uncalled exec trait methods. No test of the composed server sent more than one window: the
  helpers for it in crates/quic/tests/h3_server_g.rs (`deferred`, `drain_deferred`, `drain_buffered`) have no caller.
- **Class**: C9 COMPOSITION GAP: each contract proved, a step the caller owes left to prose.
- **Catch**: now a test, `response_longer_than_one_burst` (crates/quic/tests/h3_server_g.rs), ignored until the fix; this
  branch may change tests only. The fix should bring the proof: `conn_step_on_datagram` and `conn_step_on_timeout`
  state that the recovery they start from has `burst_sent == 0`, so a dropped call fails them. For the class, a gate
  that lists exec trait methods with no caller outside their own impl, as proof-callers does for proof fns.
- **Fix** (proposed, not made): call `burst_reset` at the start of `on_datagram` and `on_timeout`. To decide with it:
  whether data the application hands over with nothing in flight and no input due also needs a new allowance.
- **Evidence**: the test sends a 32 KiB response to a client that grants flow control and acknowledges every packet, and
  drains the backlog after each datagram as `pump_backlog` does. It fails with "the server stopped sending with response
  data owed and nothing in flight". In a scratch copy whose only relevant change is `window_room` taking `BURST` whole,
  it passes. Without the backlog drain it fails in both, for another reason: acknowledged records are not yet freed.
