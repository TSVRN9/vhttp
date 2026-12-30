# cl-asleep11: `lives_asleep_rest`, the rest of `owes_wide`

Takes over from cl-asleep7 (173ad715b), with `origin/phase-srv-int` (163c3f857) and cl-asleep8 (a0f7654d3) merged.

## Done

- **Item 4, the width a Handshake packet showed** (cl-asleep8's, merged): no path the server holds to carry 1200 bytes is
  `owes_wide`. `uses_rest::second_done` dropped its Handshake exception.
- **Item 3, a challenge drawn and not sent.** A poll that ended before a clock read left no PATH_CHALLENGE unsent on a path where it
  fits (`quic::api_spec::road::lemma_challenge_gone`). `wide_duty` now covers an owed challenge too, where `uses_rest::fit_tied`
  holds: the acts' `able` (room, a tracked record, a packet number) implies the connection's own `v_path_fits`. What the premise still
  asks of item 3 is a clock read where the two disagree.

## Open: what is left of `owes_wide`

1. The path the table has for `current_path` is not the active one, or there is none (the road: `road_upto::road_view`, from
   `road_step`).
2. That path is not held validated (`paths_valid::lemma_paths_same`, but where `answers_kept` fails).
3. `fit_tied` for a client that moved: a connection ID, the record table, `cwnd` with the bytes in flight and the burst, per path.
   recpaths' `flight_view` and `windows_told` give the flight and the window, where their own premises hold.

## The merge of phase-srv-int

`answered_in` took a `full` flag there; the path modules that cl-asleep7 carried pass `false` (as `master::validated` does).
`lemma_came_strip` is back (dropped there as uncalled; `paths_wide` calls it). `said_next` and `taken_up` take the `Unit`.

## Checked

(filled at Ready)
