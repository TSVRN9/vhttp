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
