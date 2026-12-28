# cl-close-acts: the premise `acts_left` (WIP, 2026-12-28)

This branch is `phase-cl-actok` + `phase-cl-acts-paths` (with `phase-srv-int` at e1c05bfa0) + `phase-cl-acts-lives` + `phase-cl-lift2-moves`.
`assembly::unproved` ends with `acts_left` and `lives_asleep_rest`. Not `Ready`: the merged tree type-checks, but no crate has been verified
whole on it (shell ran out of memory beside five workers; the one `rlimit` error seen is at `critic::get::lost::lemma_quiet_unspent`,
given its own solver since and not yet checked).

## Unfinished, as patches in docs/areas/cl-close-acts-wip/ (snapshots, NOT verified; apply with `git apply -3`)
| Patch | What it is for |
|---|---|
| mm-reset-through.patch | server fix in quic: no RESET_STREAM once all is acknowledged, then the arm of `act_ok::frame_left` |
| mm-path-room.patch | every path datagram to a validated address has 1200 bytes (`act_ok::dgram_left`) |
| mm-quits-settled.patch | `act_ok::order_left` of a connection that only closes |
| mm-persist-all.patch | every persistent congestion counted (`act_ok::window_left`) |
| recv2-merge.patch | the merge of `phase-cl-recv2` (`refused_live`), against ae1bd0c3a |

## Left besides
- The coordinator's rulings on MM-189, 196 to 203 and `space_done`: done on `phase-cl-actok`, to be merged; the narrowed clauses must be what stands.
- The citations gates on `quic` `rx_gone.rs` (`shut_gated_b`), and a reason for each new fn without a MIR step bound.
- Still open in `acts_left` with no worker: mm-path-act, mm-path-window, mm-rec-paths, e5-deadlines.
