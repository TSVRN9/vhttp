# cl-joinport: phase-cl-joinlives (86f3125ad) ported onto phase-cl-batch15 (4b20d25de)

Not ready. The shell type-checks but does not verify.

## Checked
- `quic` (max `lemma_low_step` 7.55M) and `quictls` (max `lemma_run_told` 7.84M) verify whole at ae707c335, seed 0.
- Shell: one run over the 136 changed modules at e285962f6 gave 35 errors. `server.rs` was not in it. The fixes after it
  (chal_went, draws, new_ids) were not re-run.
- Merged since: phase-land-paths 1b8c0bdb4 (splits `gone_told::lemma_addrs_step`); not re-checked in the shell.
- Not run: seeds 1-4, cargo test, cheap gates, the whole shell on five seeds (asked for once the merged tree verifies).

## What the server does differently
- `UnitsG::on_timer` gives its timer unit IDs whenever the unit's own part of the pool is fresh (`part_new`), not only when
  the turn's whole draw succeeded (docs/rca/2027-01-01-timer-draw-all-or-nothing.md).
- The step relation: a timer unit with a fresh part (`theorem::conn_fresh`) ensures `v_short_refused`; with none, it
  issues nothing. joinlives instead had `timer_fresh` of every timer unit in `unit_turn`.

## Open
1. The new connection ID of a connection short of one is proved only where its redraw is not due and every timer so far had a fresh part
   (`uses_rest::short_duty`); the rest stays in `assembly::unproved` through `uses_rest::lives_asleep_rest`.
   - Redraw due: the tip serves the work's connection's timer before the work and not again after, so a packet the work logs can leave a
     due redraw at the turn's end. joinlives served it after the work.
   - A timer on a stale part (a starved draw, or an ID in both pools) arms the redraw and records nothing.
2. `server.rs`: 11 errors at fa41a1d13 (marks at boot and stop, `redue::no_issue` into `fair`, `served_calm` through the
   drain, three rlimits).
3. `paths_lasts.rs` proves `paths_lasting::ripe` with persistent congestion judged at a batch's end; joinlives judges it
   while a batch is taken, asks more of `ripe`, and no module of it proves it. A new argument is needed.
4. Other modules that failed in the run at e285962f6: critic/get/whole, gone_pn, home_rtt, home_tidy, uses_rest (rlimit);
   gone_woken, home_owed, paths_counted, paths_fresh.

## Left out of joinlives (so far)
- The turn's note as a ground (`redue::noted`, `left_by`, `turn_left`, `half_noted`, module `left_id`): the server records no note, and the ground that
  is left is a refused draw unheard since (`redue::unheard_since`).
- `chals_by::lemma_taken_recent` (the tip's `lemma_taken_newest` is used).
- The `rewrite_fresh` / `rewrite_held` split, the `head_acts` / `turn_runs` renames, the `path.rs` borrow refactor,
  `heard_one::lemma_ran_one`, its form of `logrx`'s unpended/drain lemmas.
- `v_short_refused` in the `conn_step` relation, the bridge and quictls `lemma_short_timeout`: now in the timer ensures, under `ids`.
- Its `gone_paths` / `gone_paths_took` / `paths_agree` decompositions where the tip has its own.
- Its `units::on_timer` Deferred ensures (the tip never puts a timer off).

## To merge after this, in order
shutrest3 482449330, shutrest4 d82dbe395, asleep25 9e236ec58, pathact4 1e5e15cba (accepted head; was 24682d505) (re-measure `Paths::on_response`,
`lemma_path_open`, `sat_qs_rx_kp`, `receive_kept`, `lemma_pipe_grown` on five seeds), asleep26 5d08848df, recpaths16 317ef8e27, asleep27 f2f3a5f87, shutrest6 d71de3a6e,
shutrest5 f93d4205e, recpaths17 ea568fc53 (road_left proved and gone; acts_left no longer takes held),
sent1 1c6e77571 (aimed datagrams; `window_held` asks the path of closes alone).
