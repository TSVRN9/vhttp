# on_datagram's completeness clause was vacuous for a coalesced Initial ACK (found 2026-12-09, CONN-ACK, ruling CACK-R1)

- **Defect**:
  - `rx_rec_req.recorded` (crates/quic/src/conn/rx_rec.rs, CIMPL-R1) read the packets a call recorded as
    `new.recv(k).seen() \ old.recv(k).seen()`. The completeness clause `rx_rec_complete` owes an ACK event for every
    ACK frame of every recorded packet (RFC 9000 §13.1, RFC 9002 A.7).
  - In one datagram, a coalesced Initial packet carrying an ACK followed by the first Handshake packet records the
    Initial packet, then `after_frames_b` validates the handshake path and discards the Initial space
    (`discard_b(Initial)`, RFC 9001 §4.9.1), which replaced `recv_i` with `RecvPns::new`. After the call
    `recv(Initial).seen()` is empty, so `recorded` was false for the Initial packet and the clause owed no event for
    its ACK: an implementation that skipped the Initial ACK met the relation.
  - This is a spec defect: no code misbehaved, but the clause did not state what it was written to state.
- **Escape**:
  - The relation was written against `seen()`, which reads as "every packet number this space ever received", but is
    the live receive state that a space's discard resets. No non-vacuity witness exercised a datagram that both
    records a packet and discards its space.
  - The lane that wrote the relation (CIMPL-R1) left its wiring to CONN-ACK, so no proof yet consumed it; the defect
    surfaced only when the threading proof tried to discharge `recorded` across the discard.
  - Class C5 (an obligation reading state a later step of the same call resets: the clause is met vacuously).
- **Class**: C5.
- **Catch**:
  - Proof obligation: `RecvPns::received_pns()` (crates/quic/src/ack_track.rs) is a ghost history that `on_packet`
    extends, `on_ack_sent` keeps, and `RecvPns::restart` (the only way a space's discard replaces its receive state,
    conn/close.rs) keeps by its ensures. `recorded` reads it, and `discard_b` and `validate_hs_path_b` state that the
    histories are kept; the threading proof (conn/rx_ev.rs) must then discharge every recorded packet's ACK events,
    the Initial one included.
  - Non-vacuity witness: `sat_cack_r1` (conn/rx_rec.rs) records an Initial packet number, resets the space as the
    discard does, and shows that the history still holds the number while `seen()` is empty, and that
    `rx_rec_complete` over that datagram shape demands the Initial packet's `Ack(0, 0)` event.
- **Fix** (CONN-ACK, branch phase-sc-connack): the history and `restart` above; `recorded` over `received_pns()`; the four
  `RecvPns::new` reset sites in conn/close.rs now call `restart`.
