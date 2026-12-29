# cl-goneline: the gone line as one branch (row e5-deadlines, premise `acts_allowed`)

`phase-cl-goneids` (fb07b68b5) with `phase-cl-goneshut` (up to 3913addc9) and `phase-cl-gone2` (24575bb84) merged. Notes of the parts:
cl-gone.md, cl-goneids.md, cl-goneids-pn.md, cl-goneshut.md.

## What the merge kept

- `gone_idle::gone_excused`: nothing of a connection `master::spent` speaks of, and at one address nothing where the server was asked
  or a later packet of a datagram ended the connection (`closed_led`).
- `master/gone.rs` and `gone::kept_till`: no client's token cuts a closing or draining period.
- `lifecycle::enter_draining` keeps the closing deadline (RFC 9000 §10.2.2).
- `lemma_gone_timed`: the `spent` case returns first; the other branches are `phase-cl-goneshut`'s.
- `proof-callers` passes with the same `MAX_UNCALLED`: of the three born lemmas of cl-goneids.md, `quictls::lemma_born_rtt` is called by
  `gone_tls` and the two shell ones are gone with `born_gone.rs`.

## What broke though the text merged

A module only one side changed can rest on a contract the other side changed. The first hand-over of this branch (73ca03c83) checked only the
modules both sides had changed and was wrong: `gone_tls` and `amps_named` did not verify there.

- `gone_tls`, `gone_lead`: `lemma_ender_whole`'s equation now holds only for a unit that does not end the life.
- `amps_named`: `Unit::Dropped` is a datagram `theorem::shell_route` calls NewInitial, not `route_spec`; what its private lemmas need, and now
  ask, is that the ID leads to no connection.
- Fifteen fns were over 8M in the whole crates with nothing failing: `quick.sh CRATE/MOD` passes them (it runs at rlimit 4). Read
  `target/quick/CRATE.MOD.json` with `tools/rl.py`. Most came under by deleting hides.

## Red, from the parents

- `sc_conn_view --check` (fb07b68b5): hand edits in the generated `quic` files. `conn_step_counted` (from `cl-lostq`; phase-srv-int has it in
  `conn_record.rs`, with its witnesses) and `conn_reset_at` (from `cl-close-resets`, not on phase-srv-int: the generator writes its clauses
  inside `conn_step_on_reset_candidate`).
- `rfc-quantity` (fb07b68b5): `quic::api_spec::pipe_step::allowed_accept_err` changed since its vouches were reviewed.
- `mutants.sh check` (fb07b68b5 and 3913addc9): patches in `tools/mutants` apply with an offset or not at all (first: T1-M1; T1-M3 needs
  porting by hand).

## Merge with phase-srv-int

Not done here. A trial at e1526eb95 conflicts in quic `conn_vocab/sat.rs`, `pipe_step.rs`, `conn/rx.rs`, `conn/tx_build.rs`, `h3s_rx.rs`;
quictls `api_spec/qs_kp.rs`, `resets.rs`, `shut.rs`; shell `act_ok.rs`, `compose.rs`, `gone_closed.rs`, `gone_idle.rs`, `gone_lift.rs`,
`gone_stop.rs`, `gone_tls.rs`, `ran_out.rs` (deleted here, changed there), `server.rs`, `shut_ticks.rs`, `units_g/transmit.rs`; docs
`areas/cl-actok.md`, `carryovers.tsv`, `master-theorem.md`.
