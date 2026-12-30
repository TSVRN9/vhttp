# cl-asleep9: `lives_asleep_rest`, the `Close` arms

Takes over from cl-asleep5 (`docs/areas/cl-asleep5.md`).

## The merge (handed over first)

cl-asleep5 (f380a1ec5), phase-srv-int (79e8efa70) and the goneline work (b5a43fed5). What was more than a textual choice:

- `exact::reset_now` is the union: closing or open drains; the arms "quiet" and "nothing processed" stay for an open
  one, a closing one needs `reset_told` (its `rx_log` never moves, so "nothing processed" would claim every drain).
- `uses_held::close_held` keeps asleep5's form (`hs_taken`) and takes goneline's `!v_pn_dry()` (row close-dry-held).
- `uses_held::lemma_unanswered` is restated over `master::answered_in` (the statement changed under it).
- `quictls` `on_send` unfolds `v_tls_out` (the `keys_shown` clause of `conn_why_kept`).
- `gone_reset` stays removed; `gone_tls` is goneline's.

Checked: `quic`, `quictls`, `shell` whole on seed 0 (largest 7.85M, `quic` `poll_transmit_b`); the modules resolved
by hand on seeds 0-4; `cargo test`; the cheap gates but `carryovers`, which fails on e8b4df42b's subject (cl-asleep5's
own history, a merge naming phase-cl-asleep4-spent).
