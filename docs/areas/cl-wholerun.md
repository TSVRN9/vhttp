# cl-wholerun: the master theorem speaks of the running program

State when the work stopped (usage limit, 2026-12-28). Branch `phase-cl-wholerun`, from `phase-srv-int` at e1c05bfa0.
**The merged head has not been verified as a whole. It is not Ready.**

## Done (written and merged)

The six gaps of the task, each with its row and RCA (`docs/carryovers.tsv`, wr-*):

1. Every wait and every datagram sent requires a mastered history (`course::on_course`, `course::underway`): wr-no-end.
2. `wire::tallies`' four lists are one order (`order::follows`): wr-one-order.
3. `Ev::Stop` follows a wait that saw the signal (wr-stop-tied); `theorem::all_ended` is in `served_by` (wr-served-ended).
4. `Turns::stop_failed` requires `host::cut_off` (wr-exit-cause).
5. The shipped transport parameters are stated (`course::course_of`, `tp_ids::shipped_tp`): wr-params.
6. No turn writes; `Io::log` is gone; `not_served` states the line (wr-stderr).

## Open rows

- wr-turn-in-progress: the datagrams of the turn in progress are judged at its end, not as each is sent.
- wr-taken-not-received: `Ev::Recv` carries the clock of the turn that took the datagram up, not of `recvmsg`.
- wr-cut-off: `cut_off` does not repeat that what came before the failed draw was mastered.
- mc-os-log (part done): `shell::run` may spin on a socket that keeps failing.

## Verification so far

- Items 1-3 were proved at ab6d600ea, before the merge with items 4-6 (the agent's note in 99837d367).
- After it: renames (`Turns::wait` -> `wait_on_course`, `Turns::sendmsg` -> `send_underway`, `order::listed` -> `as_did`,
  `Seen::told` -> `signalled`) and the merge (8260e8622) were pushed without a rebuild. 3d0f9db26 fixes one proof the merge
  broke (`seat`, seed 0); whether every other module passes on the merged tree is not known.
- No seeds 1-4 run, no `cargo test`, no full round of the cheap gates on the merged tree.
- `scripts/carryovers.sh` fails in a shallow clone on phase 0-1's commit (not from this branch).

## Left, and the next step

1. **Next:** `scripts/quick.sh shell` (the whole crate, seed 0) on the head; also `quic`, `quictls`, `h3`, `loader`, whose
   `mem_ask`/`boot_mem` files changed.
2. Seeds 0-4 of the changed shell modules and their users (order, wire, turns, io, host, course, server, the crate root,
   units).
3. `cargo test`, the cheap gates (proof-callers, rfc-quantity, textgate, carryovers), then branch-handover and `Ready: <sha>`.
