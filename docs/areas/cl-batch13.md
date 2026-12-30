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

## Second handover: errors5 and batch 12

On phase-srv-int b460a5db0: the first handover, phase-cl-errors5 c9a912d1b, quits' merge 24d1bd1c8 and phase-srv-int.

What the merged tree needed (no statement changed by these):
- `tools/sc_conn_view.py` failed `--check` on errors5's own head: `conn_reset_at` had been split off `conn_step_on_reset_candidate` in the generated file.
  The generator now writes that split from `on_reset_candidate_ensures` (`SPLIT`).
- quic tests `reset_while_closing`: `on_reset_candidate` takes errors5's `path`.
- Proofs over the cap or over 7.5M after the merge: quictls `lemma_run_opened`, `lemma_reads_pass`; shell `lemma_reset_at`, `lemma_run_push_run`,
  `lemma_stood_at`, `lemma_few_known`, `lemma_datagram_hist`, `lemma_who_next`, `lemma_one_first`, `lemma_unit_as`, `lemma_initial_hist`, `lemma_token_addr`,
  `lemma_born_unmoved`, `lemma_since_step`, `lemma_timer_idle`, `lemma_held_on`.

Checked: quic, quictls, h3, shell whole on seed 0 (dearest 7.48M), `cargo test --workspace` (1169), ct-check (semconf 31723/31723, dumps 58/58), the cheap
gates, duvet, citations, sc_conn_view, sc_rel. MAX_UNCALLED unchanged. Not run: seeds 1-4 on the merged tree (the split proofs on their modules only),
mutants, acceptance; `cargo fmt` is not installed here.

## Third and fourth handover: quits d3ecbf819, then weave

quits d3ecbf819 (quic only) merged with nothing to mend. weave: 9402426cd, the accepted d112c1af3 with its author's mends for batches 11 and 12, which
were not reviewed apart from it. One mend of ours: the datagram arm of shell `lemma_unit_as` says the four-argument `moved_as`.

Checked: the four crates whole on seed 0 (quic on the quits tree, which weave does not touch), `cargo test --workspace` (1169), ct-check, the cheap gates.
Not run: seeds 1-4, mutants, acceptance.

## Fifth handover: goneline's batch (phase-srv-int ef1c0c685)

Merged `phase-srv-int` dfd4f159a (goneline) and then ef1c0c685 (two proof splits). weave stays at 9402426cd: the newer head
b9a34144e conflicts with goneline in `shut_ticks.rs`, `shut_why.rs` and `carryovers.tsv`, so it goes in the next batch.

Where the two sides differed:
- quic contracts, `h3s_rx`, `reset_now`, `client_reset`, `own_reset`, `drain_told`, `exact`: errors5's side.
- `shut_ticks`/`shut_why`: goneline's, which drops the `token_ended` excuse from `went_silent`.
- `gone_reset`, `tools/sc_conn_view.py`: goneline's, with newid's `KEPT_CIDS` and `REDRAW_STEP` entries put back.
- `gone_first`/`gone_lead`: goneline's `took_far` with weave's woven-acts lemmas; `lemma_led_say` now calls `lemma_run_said`.

Proofs the merge took over the cap, split with their statements unchanged: `lemma_cut_own` (facts in `lemma_cut_facts`),
`lemma_there_over` (`lemma_there_facts`), `lemma_one_first` (`lemma_one_open`). `lemma_receive_parts` now hides nothing.

Mutants: patches re-aimed at the merged lines; `EVCAP3-M2` by hand (its line moved within the fn); `PTOL-M4`'s digest
re-recorded, since losstime changed the line it replaces and the mutant makes the same change.

Still over 7.5M: `quic::conn::Connection::rewrite_active`, 7.52M on seed 0, in a file identical to `phase-srv-int`'s.

## Sixth handover: phase-cl-pathact and phase-cl-weave

On b26382e05, then phase-srv-int 2e407c31f merged in. Taken: phase-cl-pathact (its tip) and phase-cl-weave (Ready: 5d766d018).

Where the merge had to decide:

- `shut_ticks::went_silent` is `told_retire(a)` alone, stricter than either side. goneline had dropped `token_ended` (a datagram that
  closes and resets) because `told_retire` covered it; weave had dropped `told_retire` because `token_ended` did. With both gone,
  `shut_ticks::lemma_unsaid_silent` has nothing to say of that datagram. Weave's removal of the packet-numbers ground is in. Left of row
  mm-quits-settled: show that one datagram cannot have the server close, retire the client's ID and be its stateless reset.
- `roads::lemma_off_said` also covers the woven case that goneline added, a datagram that ends the connection.
- `critic::clauses::lemma_clause_witnesses` calls pathact's two witnesses, so `tools/proof-uncalled.txt` stays within `MAX_UNCALLED`.

Split or narrowed for the rlimit: `roads::lemma_off_step` (8.43M), `shut_why::lemma_gone_why` and `ending_home::lemma_ending_split`
(over the cap on seeds 1 to 4 by `dev.sh`), `settling::lemma_taken_ok` (over the cap on seed 4, whole crate),
`begun::lemma_begun_retry` (7.73M on seed 4).

Not split: `server::part_work` (7.66M where the coordinator measured; under 7.5M in this tree's seed 4 run) and
`units_g`'s `UnitsG::datagram` (7.53M on seed 4). Both are exec fns under the cap; hiding one more spec does not lower either reliably.

## Seventh handover: toldtoken and goneline

On the sixth, toldtoken 9a724581a and goneline b5a43fed5.

- goneline's `redrawn::lemma_unit_armed` and `gone_late`'s `lemma_unit_went`, `lemma_unit_paths` had no case for toldtoken's
  `Unit::Told`; added. `h3s_rx`'s reset step is one fn (`rx_tail`); `shut_why` takes toldtoken's split.
- Over the cap on the two together, split or narrowed: `quic` `poll_transmit_b` (8.21M), `told_clean::lemma_unit_stash` (8.92M),
  `gone_tls::lemma_there_prefix` (8.05M). Also `home_end::lemma_rests_end` (7.92M on its worst seed), `told_clean::lemma_apart_who`,
  `gone_home::lemma_addrs_kept`.
- ct-check's budget stage refused the budgeted fns that the two bring without a root (`route::owners`, `units_g::owners::key_of`,
  h3's `drain_all`, `free_closed`, and others). `tools/ct-driver/expected-budget.txt` now roots them, with the pipeline's verdicts;
  still 3 unpaid. Two lines whose fns are gone went (`drain_step`, `units_g::impl_units::addr_at`).

Between 7.5M and 8M, seed 0, left to split: `quic` `timeout_ends` (7.82M), `on_datagram_body_b` (7.72M); `quictls`
`qsg::logrx::lemma_walk_log`, `lemma_walk_listed`; `shell` `UnitsG::existing_told` (7.89M), `amps_named::lemma_slot_home`,
`shut_ticks::lemma_no_tick`, `lemma_timer_step_of`, `home_end::lemma_stays_till`, `born_on::lemma_stop_unit`.
`gone_pn::lemma_shut_on` is to be split with toldcorner's merge.
