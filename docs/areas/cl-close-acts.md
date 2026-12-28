# cl-close-acts: the premise `acts_left` (WIP, stopped 2026-12-28 at the usage limit)

This branch is `phase-cl-actok` + `phase-cl-acts-paths` (with `phase-srv-int` at e1c05bfa0) + `phase-cl-acts-lives` + `phase-cl-lift2-moves`.
`assembly::unproved` ends with `acts_left` and `lives_asleep_rest`. Not `Ready`: the merged tree type-checks, but no crate has been verified
whole on it (shell ran out of memory beside five workers; the one `rlimit` error seen is at `critic::get::lost::lemma_quiet_unspent`,
given its own solver since and not yet checked).

## Done
- The four branches above merged, and `phase-cl-actok` again up to 27b4aac7e (MM-189 narrowed). That last merge is NOT type-checked.
- Both citations gates pass; the seven rfc-quantity digests and ALLOW_DIGEST re-pinned after re-review (opaque and added conjuncts only).
- `acts_left` itself is unchanged by this session: no arm of it is closed on this branch yet.

## Unfinished, as patches in docs/areas/cl-close-acts-wip/ (NOT verified; apply with `git apply -3`)
| Patch | What it is for | State at the stop |
|---|---|---|
| mm-reset-through.patch | quic drops the RESET_STREAM of a stream all acknowledged, then the arm of `act_ok::frame_left` | server fix written; checks were being rerun |
| mm-path-room.patch | every path datagram to a validated address has 1200 bytes (`act_ok::dgram_left`) | furthest: its modules pass under dev.sh; `quick.sh` and tests not run |
| mm-persist-all.patch | every persistent congestion counted (`act_ok::window_left`) | part proved; `judged_all` in its own module was next |
| mm-quits-settled.patch, then -2.patch | `act_ok::order_left` of a connection that only closes | row belongs to cl-actok now; left there: the `Opened` behind another in its datagram |
| recv2-merge.patch | the merge of `phase-cl-recv2` (`refused_live`), against ae1bd0c3a | `critic::retried` passes; the rest of shell to be rechecked in smaller pieces |

mm-path-window was assigned last and nothing is written for it.

## Who has what
This session: mm-reset-through, mm-path-room, mm-persist-all, mm-path-window, the recv2 merge. cl-actok: mm-quits-settled, the MM rulings.
cl-acts-paths: mm-path-act (1), (3), (5), mm-rec-paths. e5-deadlines: nobody.

## Next step
1. With no other worker running (a shell or quic check needs about 7 GB of the 15), `scripts/quick.sh` shell, quictls, quic on this branch;
   check `critic::get::lost::lemma_quiet_unspent`.
2. Apply mm-path-room, verify, hand over; then recv2-merge, then mm-reset-through.
3. Still owed to the coordinator: the narrowed MM clauses from cl-actok merged, and a reason for each new fn without a MIR step bound.
4. Merge `phase-cl-acts-paths` at b2389c50c (Ready: 42b1c046f; not merged here): `master::underway` and `asked_still` changed, so did
   quic `conn/cids.rs` and `conn/rx.rs`.
5. Merge `phase-cl-actok` at b1f7b435c, not its tip (from cl-actok: MM-198 (a), the MM-202 clause, `space_done`; checked by module only). The commits
   after it are MM-203, unfinished (`sized_since.rs` fails). mm-resent-acked is open again as a server bug on the same send path as
   mm-reset-through. cl-actok does not take e5-deadlines.
