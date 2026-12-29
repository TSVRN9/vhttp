# cl-goneline: the gone line as one branch (row e5-deadlines, premise `acts_allowed`)

`phase-cl-goneids` (fb07b68b5) with `phase-cl-goneshut` (ac40c19ff) and `phase-cl-gone2` (24575bb84) merged. Notes of the parts:
cl-gone.md, cl-goneids.md, cl-goneids-pn.md, cl-goneshut.md.

## What the merge kept

- `gone_idle::gone_excused`: nothing of a connection `master::spent` speaks of, and at one address nothing where the server was asked.
- `master/gone.rs` and `gone::kept_till`: no client's token cuts a closing or draining period.
- `lifecycle::enter_draining` keeps the closing deadline (RFC 9000 §10.2.2).
- `lemma_gone_timed`: the `spent` case returns first; the other branches are `phase-cl-goneshut`'s.
- `proof-callers` passes with the same `MAX_UNCALLED`: of the three born lemmas of cl-goneids.md, `quictls::lemma_born_rtt` is called by
  `gone_tls` and the two shell ones are gone with `born_gone.rs`.

## Red, from the base

Each fails at fb07b68b5 too:

- `sc_conn_view --check`: hand edits in the generated `quic` files. `conn_step_counted` (from `cl-lostq`; phase-srv-int has it in
  `conn_record.rs`, with its witnesses) and `conn_reset_at` (from `cl-close-resets`, not on phase-srv-int: the generator writes its clauses
  inside `conn_step_on_reset_candidate`).
- `rfc-quantity`: `quic::api_spec::pipe_step::allowed_accept_err` changed since its vouches were reviewed (the merge's file).

## Merge with phase-srv-int

Not done here. A trial at e1526eb95 conflicts in quic `conn_vocab/sat.rs`, `pipe_step.rs`, `conn/rx.rs`, `conn/tx_build.rs`, `h3s_rx.rs`;
quictls `api_spec/qs_kp.rs`, `resets.rs`, `shut.rs`; shell `act_ok.rs`, `compose.rs`, `gone_closed.rs`, `gone_idle.rs`, `gone_lift.rs`,
`gone_stop.rs`, `gone_tls.rs`, `ran_out.rs` (deleted here, changed there), `server.rs`, `shut_ticks.rs`, `units_g/transmit.rs`; docs
`areas/cl-actok.md`, `carryovers.tsv`, `master-theorem.md`.

## Checked

At 73ca03c83 and before: seed 0 of the shell modules both sides changed (`closed_h3`, `compose`, `critic::goodbye`, `drain_told`, `gone`,
`gone_first`, `gone_idle`, `gone_kept`, `gone_told`, `over`, `theorem`), `act_ok`, `gone_held`; seeds 0-4 of `gone`, `gone_first`,
`gone_idle`, `gone_kept`, `gone_told` (dearest 6.49M); `cargo test --workspace`; the cheap gates but the two below. Not run: a whole crate,
ct-check.
