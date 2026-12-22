# Old receive keys dropped before the new ones were used

Defect: after our own key update, `KeyPhase` kept the previous receive keys for 3 PTO counted from the update itself
(`rotated` set `prev_until`, `kp_timeout_step` dropped them at it), whether or not a packet under the new keys had
arrived. RFC 9001 §6.1: "An endpoint MUST retain old keys until it has successfully unprotected a packet sent using
the new keys." If the peer's first packet under the new keys took longer (loss, an idle peer), its delayed packets under
the old keys were tried with the next keys, failed, and counted toward the integrity limit. `may_initiate` had the same
clock, so a second update could also discard them.

Escape: the exec code was proved against `kp_timeout_step` and `may_initiate`, and both transcribed §6.5's SHOULD ("no
more than three times the PTO after having received a packet protected using the new keys") without its starting
point. The MUST of §6.1 had no quote in the tree; its row in docs/requirements.md stayed open:4d.

Class: C7 (a MUST with no clause). Catch: §6.1's sentence is quoted at `kp_prev_due`, which `KeyPhaseApi::on_timeout`
and `initiate` ensure through `kp_timeout_step` and `may_initiate`. `lemma_kp_order`
(crates/quic/src/api_spec/p4d_order.rs) proves one step of the history form, that receive keys leave only once a packet
of a newer phase was opened, and does not verify against the old relations. It is not yet connected to the server: no
`QuicServerG` step is proved to meet its premise `kp_ev_ok`, so it is no catch for the server until carryover req-4d
closes.

Fix: `kp_prev_due`: a packet under the current keys was opened (`first_rx`), 3 PTO ago; `prev_until` is set by that
packet. Until then there is no deadline and no further update of ours.
After it, near the confidentiality limit (`ku_close_at`), the update does not wait the 3 PTO (§6.6's MUST over §6.5's
SHOULD).

Evidence: mutant P4D-M7 (`on_timeout` without the `first_rx` test).
