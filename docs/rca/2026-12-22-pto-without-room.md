# A PTO armed with no room for its probe (dq-pto-no-room, 2026-12-22)

- **Defect**: RFC 9002 §6.2.2.1: "If no additional data can be sent, the server's PTO timer MUST NOT be armed until datagrams have
  been received from the client". `amp_blocked_spec` read this as an anti-amplification budget of 0. A probe needs its packet's
  overhead and a byte of frames, and an Initial needs a 1200-byte datagram (§14.1). With a smaller budget the PTO was armed, fired,
  doubled `pto_count` and sent nothing, so the first PTO that could send came later than the RFC has it.
- **Escape**: the proofs held, of a threshold taken from A.8's pseudocode ("server is at anti-amplification limit"). `probes_out`
  (an owed probe that fits goes out) used the exact room, `probe_fits`; nothing required the two readings of "can be sent" to agree.
- **Class**: C20, RFC scope: a condition of the RFC ("no additional data can be sent") encoded narrower than its text. The same
  sentence had been read twice, in two specs.
- **Fix**: `pto_blocked_spec(k)`, per space: the path is not validated and `probe_fits`'s room is missing. `rfc_pto_time` gives such a
  space no deadline. The loss time stays before that check, as in A.8.
- **Peers**: not compared for this point.
- **Catch**: `next_timeout_ok`'s `v_ld_alone` and `conn_step_on_timeout`'s `pto_timed`, both over `ld_env`, which reads the room.
- **Evidence**: `no_pto_without_room_for_a_probe` (crates/quic/tests/pto_loss_time.rs): with under 40 bytes of budget left the timer
  was 999 ms before the fix, and is now the handshake's deadline; after the client's next datagram the PTO fires once, as the first.
- **Weaker by intent**: `rec_waits` and `burst_armed` demanded a timer for a space with some budget but no room for a probe. They no
  longer do, since that timer is the one the RFC forbids. The client's next datagram or the handshake's deadline ends the wait.
