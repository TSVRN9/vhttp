# cl-rec2: the master theorem, after cl-holerec

Continues `docs/areas/cl-holerec.md` (branch `phase-cl-holerec`). Order: items 1-2 (persistent congestion, handed over alone), 3 and 5, 4 and 7, 6.

## Items 1-2: persistent congestion

Server (done, from `wip/holerec-pc`): each lost batch keeps the duration of the moment it was declared lost (RFC 9002 B.8), and `pc_apply` judges by it.

Rulings (RFC side of the open choices):

- The duration is that of the estimate as it stood when the later packet was declared lost. For a loss found by an ACK frame that is after the
  frame's own RTT sample (A.7). `master::lost_duration` says it.
- "Declared lost together" is by one look for losses: one ACK frame or the loss timer, whatever the controller did between the two acts
  (`master::lost_together`). The old disjunct (only losses between) stays.

Proof, not done:

- `shell/src/priced.rs` (written, not yet verified): every lost batch waits with `lost_duration` of its packets. It joins `home::sync`; its
  `lemma_priced_keep` serves every step but `Lost`, `lemma_priced_lost` that one.
- `Lost` by timer (`home::lemma_calm_step`, `late::lemma_lost_slack`): needs the step's `mad` to be `their_mad` (add to `late::in_time`; source
  `mads_by`), the record not yet lost in the acts, and the last packet opened not to have fated it (`ruling::over`; the record known to the acts is
  from `decided::agrees`).
- `Lost` by ACK frame (`doomed::lemma_doomed_ack`): state the frame `n` with `lost_by_frame`, and `rtt_acked(.., n, ..) == state.v.rtt`
  (`quic::api_spec::ld_verdict::lemma_lost_sampled`, verified).
- `home_lasting::lemma_shown` then takes the duration from the batch (`ld_persist::theorem_persistent` now names it).
- Critics and RCA.

## Where items 1-2 stand (dev.sh, seed 0; not a check)

Pass: shell late, home, home_ack, home_fired, home_rtt, home_run, home_log, priced, priced_ack, doomed, fated; quic `api_spec::ld_persist`.
Fails: `shell::home_lasting` `lemma_shown` and `lemma_lasting_declared`. `lemma_shown` now asks `priced(.., r.at(v), ..)` and
`their_mad(tls(..a))`, which `lemma_lasting_declared` cannot yet give. The walk (`lemma_lasting_step`, `range`, `join`, `weave`, `woven`,
`lasting_on`) needs the price at each Pump step before a unit's first packet (`v < p`): none of those steps is a frame's, so it
follows from `home::sync` at the view by `lemma_priced_keep`, and by `home::lemma_calm_range` where a timer declared a loss.
Also open from the whole-crate run: rlimit in `shell::credit`, `critic::decided`, `critic::used`, `quictls::qsg::QuicServerG::receive_kept`.

Lesson: `lemma_quiet_slot` and the `lemma_quiets_*` went from out of budget to under 52% by taking every `hide` out
(verus-proof-techniques, move 14).
