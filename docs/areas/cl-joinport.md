# cl-joinport: phase-cl-joinlives (86f3125ad) ported onto phase-cl-batch15 (4b20d25de)

Not ready. The shell type-checks but does not verify.

## Checked
- `quic` verified whole, seed 0, BEFORE `v_short_refused` was added (conditional on `ids`) to the timer ensures; not re-run since.
- `quictls` verified whole, seed 0.
- Shell: one run over the 136 changed modules at e285962f6 gave 35 errors. `server.rs` was not in it. The fixes after it
  (chal_went, draws, new_ids) were not re-run.
- Not run: seeds 1-4, cargo test, cheap gates.

## Open
1. `paths_lasts.rs` (the tip's own module) proves `paths_lasting::ripe` with persistent congestion judged at a batch's end.
   joinlives judges it while a batch is being taken (`pump_acts`: `b.lost && pc_due(v, b)`, over the records up to `next`), and its
   `ripe` asks also for `counted_at`, `fresh` and the path's RTT at earlier views. joinlives takes `ripe` as a premise of
   `lemma_tab_step_lasting` and no module of it proves it. So this needs a new argument; whether `counted_at`'s second clause holds
   of a second lot of one 1-RTT batch on path 0 is not checked.
2. `server.rs` is the tip's form. The merged step relation and run predicate ask what joinlives' server proved and it does not
   yet: `order::kept` / `order::timers_first`, `redue::no_issue` / `turn_left`, and `theorem::timer_fresh` in `unit_turn`.
3. `timer_fresh` is not true of every timer unit of the tip's server, which serves a due timer with `ids` false and draws nothing.
   Proposed: `UnitsG::on_timer` takes `ids = part_new(rnd)` as `on_timer_of` does; drop `timer_fresh` from `unit_turn`; the timer's
   `unit_ok` says `timer_fresh ==> v_short_refused`; `redue::refused` gets the arm "the part was not fresh", excused because a held
   or doubled candidate is a repeat.
4. Other failing modules of the run: critic/get/whole, gone_pn, home_rtt, home_tidy, uses_rest (rlimit); gone_woken, home_owed,
   paths_counted, paths_fresh, redue.

## Left out of joinlives (so far)
- `chals_by::lemma_taken_recent` (the tip's `lemma_taken_newest` is used).
- The `rewrite_fresh` / `rewrite_held` split, the `head_acts` / `turn_runs` renames, the `path.rs` borrow refactor,
  `heard_one::lemma_ran_one`, its form of `logrx`'s unpended/drain lemmas.
- `v_short_refused` in the `conn_step` relation, the bridge and quictls `lemma_short_timeout`: now in the timer ensures, under `ids`.
- Its `gone_paths` / `gone_paths_took` / `paths_agree` decompositions where the tip has its own.
- Its `units::on_timer` Deferred ensures (the tip never puts a timer off).

## To merge after this, in order
shutrest3 482449330, shutrest4 d82dbe395, asleep25 9e236ec58, pathact4 24682d505 (re-measure `Paths::on_response`,
`lemma_path_open`, `sat_qs_rx_kp`, `receive_kept`, `lemma_pipe_grown` on five seeds), asleep26 5d08848df, recpaths16 317ef8e27.
