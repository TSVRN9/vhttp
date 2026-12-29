# cl-batch13: merge batch on batch 11

## First handover: losstime and newid

On phase-cl-acts2 b73046202: phase-cl-losstime 8531533a0 and phase-cl-newid b406c485f, then 8920aca8d.

What the merged tree needed (no statement changed by these):
- quictls `QuicServerG::retire`: newid's `v_armed_kept` is in `conn_cids_by`; a closed connection wants no ID.
- quictls `closing::lemma_receive_error`: 10.2M in the merged crate; `hide(pipe_mid)`, as phase-cl-errors5 312e21372 has it.
- Proofs over the budget after the merge, split or rid of their `hide`s: quic `lemma_freed_timers`, `lemma_accept_failed_walked`; shell `lemma_kept_streams`,
  `lemma_request_sound`, `lemma_timer_idle`, `lemma_open_fine`, `lemma_answered_else`.

Checked: quic, quictls, h3, shell whole on seed 0 (dearest 7.42M), `cargo test --workspace` (1129), ct-check, the cheap gates, duvet. Not run: seeds 1-4 on
the merged tree (the split proofs on their modules only), mutants, acceptance.
