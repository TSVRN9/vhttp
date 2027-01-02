# cl-joinport: phase-cl-joinlives (86f3125ad) ported onto phase-cl-batch15 (4b20d25de)

The port verifies module by module. phase-land-paths' fix-ups, shutrest3, shutrest4 and asleep25 are merged in; the rest of the list
at the end is not yet.

## Checked
At 1166fc6c9:
- every shell module with code (590), seed 0, in five runs: 0 errors, nothing over 7.94M.
- the 31 shell modules changed since d20550aac, and the modules run with them, seeds 1-4: nothing over 8M (`client_reset` after
  its last split: seeds 0-4).
- `cargo test --locked --workspace` passes; the text gates and `cargo check --all-targets --all-features` pass.
- not run: any crate whole, ct-check, mutants; quic since d20550aac but for `conn_vocab::sat` (the one file changed), seeds 0-4.

At d20550aac:
- quic and quictls whole, seeds 0-4 (`scripts/rlimit-seeds.sh`). quictls passes (dearest 7.8M). quic had one fn over, `lemma_path_open`
  (8.5M, seed 2); it was split after the run and its module alone passes on seeds 0-4. quic was not run whole again.
- The 133 changed shell modules in one run, seeds 0-4 (no whole-crate run: the coordinator's). Seeds 1-4 each found fns over 8M, all cut
  down since. Every module changed after seed 0's run then passed again on seeds 0-4 (one run over the eight). Seed 0's run: 4381
  verified, 0 errors. Dearest left: `paths_heard::lemma_dg_no_drop` 7.94M, `server::work_one` 7.84M.
- `cargo test --locked --workspace` passes. The cheap gates pass but those under "State of the gates".

## What the server does differently
- `UnitsG::on_timer` gives its timer unit IDs whenever the unit's own part of the pool is fresh (`part_new`), not only when
  the turn's whole draw succeeded (docs/rca/2027-01-01-timer-draw-all-or-nothing.md).
- The step relation: a timer unit with a fresh part (`theorem::conn_fresh`) ensures `v_short_refused`; with none, it
  issues nothing. joinlives instead had `timer_fresh` of every timer unit in `unit_turn`.
- The server change is its own commit (fa41a1d13); its test is `a_timer_with_a_fresh_part_issues_the_id_owed`. master's draw rules are
  as they were.

## State of the gates
All pass at 1166fc6c9, with `MAX_UNCALLED` and the digests as phase-land-paths set them.

## Open
1. The new connection ID of a connection short of one is proved only where its redraw is not due and every timer so far had a fresh part
   (`uses_rest::short_duty`); the rest stays in `assembly::unproved` through `uses_rest::lives_asleep_rest`.
   - Redraw due: the tip serves the work's connection's timer before the work and not again after, so a packet the work logs can leave a
     due redraw at the turn's end. joinlives served it after the work.
   - A timer on a stale part (a starved draw, or an ID in both pools) arms the redraw and records nothing.
## Changed on the way
- `paths_lasts`: joinlives judges persistent congestion at every take of a lost batch, so a `Persist` can go out while a batch is taken.
  Its count at the batch's last packet leaned on `homed` (no path started another), which a moved connection is not. The walk now carries
  `mid_clean` (no such `Persist` went to the first path's address) and needs no premise.

## Left out of joinlives
- `paths_lasting::fresh`, and `ripe`'s clause that the path has a round-trip estimate at every earlier step: the merged `lemma_tab_shown` reads neither
  (the tip's `vouched` gives the age of a packet).
- The turn's note as a ground (`redue::noted`, `left_by`, `turn_left`, `half_noted`, module `left_id`): the server records no note, and the ground that
  is left is a refused draw unheard since (`redue::unheard_since`).
- `chals_by::lemma_taken_recent` (the tip's `lemma_taken_newest` is used).
- The `rewrite_fresh` / `rewrite_held` split, the `head_acts` / `turn_runs` renames, the `path.rs` borrow refactor,
  `heard_one::lemma_ran_one`, its form of `logrx`'s unpended/drain lemmas.
- `v_short_refused` in the `conn_step` relation, the bridge and quictls `lemma_short_timeout`: now in the timer ensures, under `ids`.
- Its `gone_paths` / `gone_paths_took` / `paths_agree` decompositions where the tip has its own.
- Its `units::on_timer` Deferred ensures (the tip never puts a timer off).
- The tip's `redrawn` (every short open connection has a redraw armed): its one caller, `id_quiet::lemma_id_quiet`, took joinlives' form
  ("one that holds the IDs it wants owes none"), so it went, with quictls `lemma_armed_*` that only it called.
- Proof functions of joinlives whose only callers are in forms the tip replaces: in `answers`, `blind_gone`, `counted`/`road_upto` (the second
  copies), `draws`, `gone_home`, `home_owed`, `marks`, `paths_valid`, `road_held`, `wire`, `units_g::routes::lemma_fresh_part`, quictls
  `lemma_sent_wants`.
- `tools/proof-uncalled.txt` is the tip's plus eight rows. joinlives' other rows name lemmas that are not here or that now have a caller.

## Every shell module, after asleep25
A whole-crate run by the coordinator of d20550aac with the fix-ups failed six functions: modules the port had never checked
("changed modules and direct users" had missed them). So every shell module with code in it was run on seed 0, in five runs over
the file list (590 modules; `critic::get`, `rfc9110` and `units_g` are no modules to Verus). What failed or was over 8M, and the fix:
- `moved_over::lemma_token_frame`: `token_came` asks that a packet opened no later than the datagram gave the token. The acts before
  a `Reset` are now known to be of no later event (`client_reset::reset_after`, ensured by `lemma_lift_resets`).
- `critic::frames::lemma_timed_unit`: the critic's `timed` carries the timer step's two draw clauses.
- `late_room::lemma_room_at_read`: `close_fits` counts by `bytes_close`.
- `uses_tls` (`lemma_since_cut` never proved the token field; `lemma_tls_acts` over the limit), and over the limit or over 8M:
  `paths_q_quiet::lemma_ending_unit_o`, `gone_probed_room::lemma_probed_room`, `took_read::lemma_packet_end` (seed 1),
  `later_room::lemma_unfit_either`, `shut_owes::lemma_close_sent_in`, `chal_live_run::lemma_sent_step` and `lemma_else_same`.

asleep25 met the port in one place: its `long_pto` holds only of a client with one address, and our `gone_paths_took` proves
`first_ended` of moving clients too, so `first_ended` asks `long_pto` under one address (`gone_first::long_at`).

## To merge after this, in order
pathact4 5a9811046 (re-measure `Paths::on_response`,
`lemma_path_open`, `sat_qs_rx_kp`, `receive_kept`, `lemma_pipe_grown` on five seeds), asleep26 5d08848df, recpaths16 317ef8e27, asleep27 f2f3a5f87, shutrest6 d71de3a6e,
shutrest5 f93d4205e, recpaths17 ea568fc53 (road_left proved and gone; acts_left no longer takes held),
sent1 1c6e77571 (aimed datagrams; `window_held` asks the path of closes alone),
shutrest7 427fe8e2d (server fix in quic: a later ACK does not shorten the closing period), sent3 a3c476ac4, asleep28 bfc79a897,
shutrest9 6ea6dc3fd, sent4 c1930123e, asleep29 a7abe20e4, asleep30 593286efb.
