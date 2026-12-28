# WIP, unverified as a whole: not part of the tree. Apply with `git apply <file>`. Delete this folder before the merge.

| Patch | Base | State | Left |
|---|---|---|---|
| arm-e-quic.patch | 27be5fa5d | E1 (walk stops at the first packet in error), `conn_step_pass`, `ConnApi::on_more`, `api_spec/passes.rs` (E2 spec, E3, E4), `open_next_b`, the passes loop, `pipe_mid`/`accept_mid` over passes (seed 0 dev.sh for passes.rs only) | `h3s_rx`, `h3s_kp` do not verify; `h3s_glue`, `pipeline`, `conn_on`, `conn_fed`, `compose`, witnesses, tests, RCA, seeds; then quictls (E5, E6), shell (E7, E8) |
| offsets.patch | a73c42967 | exact offsets in quictls (close-opened's O steps) | stopped midway |
| gen-tried.patch | a73c42967 | old key generations (close-opened's G) | stopped early |
| walk-types.patch | 911bd42de | option T in quic | superseded by option R |

E9 (461b6db8f, 6b2a242fb) is merged into the branch. It removes no reachable run from the premise.

The critic (69199e366, `shell::critic::second_error`) is merged; arm-e-critic.patch is superseded by it.

E8 changes behaviour: with option R, [bad Initial][good Initial] starts the connection and closes it; `first_packet_behind_an_error_begins` and `error_in_front_closes` in crates/quic/tests/pipeline.rs expect today's behaviour. The live accept path is `h3s_glue::accept_conn`.
