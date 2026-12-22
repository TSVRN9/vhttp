# A PTO armed and fired beside another space's loss time (dq-pto-over-loss, 2026-12-22)

- **Defect**: RFC 9002 §6.2.1: "The PTO timer MUST NOT be set if a timer is set for time threshold loss detection". The
  loss time took precedence over the PTO only in its own packet number space. `next_timeout` took the earliest of the three
  spaces' timers, and `rs_timeout_r` fired the PTO of any space that was due, while another space's loss time was pending.
  During the handshake this gave a probe and a doubled `pto_count` that the RFC does not allow.
- **Escape**: the proofs held, of the wrong statement. `rterm(v, k, ..)` was written per space, from the loop in the code:
  "this space's loss time, else this space's PTO". Every ensures above it quantified over `k` and used `rterm`, so code and
  spec made the same mistake. Appendix A.8 has one timer: `GetLossTimeAndSpace` over all spaces, and only with no loss time
  `GetPtoTimeAndSpace` over all spaces. The §6.2.1 sentence was cited nowhere; the duvet open list
  (`rfc9002#section-6.2.1 5`) is what made someone read it against the code.
- **Class**: C20, RFC scope: a rule encoded outside the scope its text gives it. The variant: the RFC states a rule over all
  packet number spaces, and the spec states it for each space, here because it was restated from the code.
- **Fix**: `crates/quic/src/api/ld_timer.rs` transcribes A.8 and A.9 over the recovery's view. `next_timeout` sets
  the loss time of any space first; `on_timeout` runs the loss passes, then fires at most one PTO, of the space whose
  deadline is earliest, only with no loss time left in any space. It takes one backoff step, and the other spaces with
  data in flight owe a probe beside it (§6.2.4's SHOULD).
- **Peers**: quinn-proto 0.11.9, quiche 0.24.0 and ngtcp2 (ngtcp2-sys 0.3.0) all take the earliest loss time of any space
  first, send no PTO on a loss expiry and add one to `pto_count` per PTO. quinn and quiche probe one space; ngtcp2's server
  also probes Handshake when Initial data is in flight. On one point we differ: a PTO already due once the loss pass has
  run fires in the same `on_timeout` call. A.9 re-arms the timer in the past there, and a timer in the past fires at once.
- **Catch**: proof obligations, both ways. `next_timeout_ok` requires `v_ld_alone` (a returned timer is no PTO beside a loss
  time) and `v_rec_armed` (the timer covers A.8's); `conn_step_on_timeout` requires `pto_timed` (`pto_ran`: the backoff
  and the probes owed move exactly when A.9's PTO expired). `lemma_pto_beside_loss_time_rejects` shows that the specs refuse
  the original behaviour.
- **Evidence**: `no_pto_beside_another_spaces_loss_time` (crates/quic/tests/pto_loss_time.rs) has an Initial loss time at
  307.5 ms and a Handshake PTO at 300 ms. Before the fix `next_timeout` returned 300 ms. Mutants PTOL-M1 (a PTO armed beside
  a loss time), PTOL-M2 (one fired beside it), PTOL-M3 (§8.1's block stops the loss timer) and PTOL-M4 (an eviction clears a
  loss time).

## The same class elsewhere

Each rule of RFC 9002 over all packet number spaces, against the spec that states it:

| rule | here | verdict |
|---|---|---|
| §6.2.1, A.8: no PTO beside a loss time | per space | wrong, fixed |
| A.9: one PTO, one backoff step per expiry | every due space fired, in one backoff step | right; now one space fires, the others with data in flight owe a probe |
| §6.2.2.1, A.8: the amplification limit stops the PTO, after the loss time was considered | `rec_due` dropped a space's loss time too, so a loss was not detected while blocked | wrong, fixed |
| §7.6.2: persistent congestion "SHOULD consider packets sent across packet number spaces" | `pc_declared` was over one lost batch, which is of one space; an acknowledged packet of another space between the two did not end the run | wrong, fixed: a batch keeps when another space was last acknowledged (`pc_floor`), and only packets sent after it are candidates. Test `an_acknowledged_packet_of_another_space_ends_the_run` |
| §6.2.1: the backoff applies across all spaces, reset by an acknowledgment | one `pto_count` | right |
| §6.2.2, A.11: discarding keys resets the timers and `pto_count` | `discard_b`, over the shared count | right |
| §7, B.2: one congestion window, bytes in flight and recovery period per path | per path, all spaces | right |
| §7.7: the burst limit | one `burst_sent` | right |

An eviction (`rs_evict`) was correct under the per-space spec and would not have been under the new one: emptying a store
clears its loss time, which can expose another space's PTO that is already due. It now evicts from a store with two records.
