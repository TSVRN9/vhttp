# A connection that refused the client's parameters closed on a PTO without their max_ack_delay (2026-12-28)

- **Defect**: `Connection::on_peer_params` closed with TRANSPORT_PARAMETER_ERROR without keeping parameters that parsed but were refused (a wrong
  `initial_source_connection_id`). The closing period, three PTOs (RFC 9000 §10.2), was then of the default max_ack_delay of 25 ms. A client
  naming 1000 ms had its connection dropped after 3.07 s where the statement (`kept_for`, over `their_mad`) has 6.0 s. It is a narrow MUST/SHOULD:
  RFC 9000 asks for the period as a SHOULD, and the statement takes the client's delay.
- **Mended**: the parameters are kept, and the streams table installed with them, before the close. Run:
  `crates/quic/tests/idle_gone.rs`, `refused_params_kept_three_pto_of_their_ack_delay` (fails without the fix).
- **Escape**: nothing said what delay a refused connection's PTO is of. `on_peer_params`' ensures spoke of the parameters only when they were
  accepted, and `master::gone_ok` excuses connections closed in their first datagram (`gone_excused`), the only ones that reach this.
- **Class**: a value read after an early return that the early return skipped storing. **Sweep**: the other early exit of the same function is
  "no longer open, or already known", where nothing closes; a TLS alert tells no parameters (`PeerParams` is in the accepted flight alone).
- **Catch**: an ensures of `on_peer_params` (`on_peer_params_ensures`, `conn_step_on_peer_params`): parameters handed to an open connection set
  `peer_mad`, refused or not. With the old early return it does not verify.
- **Statement**: `master::gone_ok`; the case is still within `gone_excused` until the born-closed proof lands (`docs/areas/cl-gone.md`).
