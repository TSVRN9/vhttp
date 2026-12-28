# WIP, unverified as a whole: not part of the tree. Apply with `git apply <file>`. Delete this folder before the merge.

| Patch | Base | State | Left |
|---|---|---|---|
| arm-e-quic.patch | 27be5fa5d | E1 (the walk stops at the first packet in error and says where), `conn_step_pass` and `ConnApi::on_more` | callers do not run the further passes; quictls (E5, E6) does not follow; shell E7, E8; E2-E4 not reported finished |
| offsets.patch | a73c42967 | exact offsets in quictls (close-opened's O steps) | stopped midway |
| gen-tried.patch | a73c42967 | old key generations (close-opened's G) | stopped early |
| walk-types.patch | 911bd42de | option T in quic | superseded by option R |

E9 (461b6db8f) is merged into the branch, not on patches: its agent's verification report is still to come.

The critic (69199e366, `shell::critic::second_error`) is merged; arm-e-critic.patch is superseded by it.

E8 changes behaviour: with option R, [bad Initial][good Initial] starts the connection and closes it; `first_packet_behind_an_error_begins` and `error_in_front_closes` in crates/quic/tests/pipeline.rs expect today's behaviour. The live accept path is `h3s_glue::accept_conn`.
