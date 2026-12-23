# A send by a window that persistent congestion had ended (dq-gate-persist, 2026-12-22)

- **Defect**: a lost packet is detected in one call and declared to the congestion controller by a later pump step. While one
  waited, the gate (`cwnd_gate`) was half the window, "so deferring the declaration never lets more out than declaring at once".
  When the waiting packets show persistent congestion the declaration leaves the minimum window (RFC 9002 §7.6.2: "the sender's
  congestion window MUST be reduced to the minimum congestion window"), so up to half a window went out that the loss had ended.
- **Escape**: the sentence was a comment. No theorem compared the gate with the window the declaration leaves; the proofs said
  what the gate is, and that the declared packets are the detected ones, in order.
- **Class**: C1, a claim in prose that no `ensures` states.
- **Fix**: while a lost packet waits the gate is 0: only a probe that a PTO owes goes out. The pump steps that end the wait need no
  packet from the peer, and the server does not sleep before them.
- **Peers**: quiche, quinn and ngtcp2 run the congestion controller in the call that detects the loss, so none has the wait.
- **Catch**: `theorem_none_on_stale_window_rfc9002_7_3_2` (crates/quic/src/api_spec/ld_fold.rs), over a connection's whole history:
  whatever was detected lost before a packet that is no probe is declared, unless its keys were discarded (§6.4). With
  `theorem_declared_in_order` the window each such packet went by is `window_run` over every loss detected.
- **Evidence**: `nothing_goes_out_by_a_window_that_a_loss_has_ended` (crates/quic/tests/cwnd_use.rs).
