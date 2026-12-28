# cl-close-errors: what `assembly::errors_answered` still asks

State: **the premise stands, unchanged.** No code or proof changed. This file says what a next attempt has to do. Everything below is read
from the definitions; none of it is proved or run.

The premise is `packet_met(.., bad = true)` in `packets_left::corner_at` (lives that were there) and `first_met::first_left` (the life the
datagram began).

| Arm | Also in `packets_opened` | What removes it | Row |
|---|---|---|---|
| a packet in error in front of another (`before_error`, `first_behind`) | no | server: the walk hands over every error with its place, `on_datagram` judges each at its turn | gate-walk-errors |
| turned away out of order (`turned_oddly`, `full_oddly`) | yes | exact offsets in `Opened`, and for errors the walk fix above | gate-log-offsets |
| the first datagram's numbers (`!first_shows`) | yes | server: the walk reads each number with those of the packets in front | gate-first-num |
| a key generation `must_try` leaves out | yes | quic invariant: old keys kept three PTOs, tied to the acts | e4-gen-tried |
| the life was over (`was_over`) | yes | the reasons of `end_known` that `ending` lacks | e4-end-wide |

## Order of work

1. **The walk judges every error in order.** It is the only arm that is errors' alone, and the one where the server falls short of RFC 9000
   §12.2 ("MUST individually process each QUIC packet"). Errors are judged after all other packets of the datagram (`qs_where::judged_after`),
   so a bad packet with a good one behind it also fails `in_order_at`: exact offsets alone would not close `turned_oddly` for errors.
2. The change is to the type of the walk's result (`Option<(u64, SpecPlain)>`, one error, to the errors with their places). A search for that type
   and its accessors finds about 250 lines in 49 files of quic and 135 in 24 of quictls. It is a job of its own, not a lemma in the shell.
3. Then gate-log-offsets, gate-first-num, e4-gen-tried, e4-end-wide, each of which narrows `packets_opened` too.

## Not to mistake for progress

- Adding `!ending(..)` to the corner: `ending` is already a disjunct of `seen_to`, so the premise would ask the same.
- The 1-RTT half of `before_error` ("a 1-RTT packet behind") is gone (E9, `whys::lemma_errs_front`), but it was unreachable: a packet in front of
  another has a long header, its keys are not discarded, and a 1-RTT packet is tried only once the handshake is complete, which discards them
  (`qs_opens::lemma_done_long_gone`). So no run left the premise by it; the arm of two packets in error stays.

## gate-walk-errors: a second look (2026-12-28, cl-walk-errors; read, nothing proved or run)

Not done. A smaller cut of the parent's design (all errors handed over, one chosen after the packets), for whoever takes it:

- In the connection the handed error is used to close in one place, the call of `close_on_error` in `conn/rx.rs` (`on_counted_open_b`). `gate_packet`
  is `&self` and `ok == gate_spec`, so choosing is a loop before that call, over the errors, for the first that passes.
- `walk_own` keeps only errors to the first packet's ID, so `close_on_error`'s ID check is the same for all of them.
- `SpecRx.error` can stay the last one, with the earlier ones in a new field. The walk's specs then only gain a component, and the inner connection specs
  keep `Option<(u64, SpecPlain)>`, read as "the chosen one".
- What still cascades: every caller of `conn_step_on_datagram(.., rx.packets, rx.error, ..)` in quictls must say which error was chosen (`exists`), so
  quic, quictls and shell have to move in one commit. There is no smaller step that verifies and fixes the server.
- To pay for: one `c_gate` for each earlier error (`c_dgram` pays one), and the list's memory in the walk.
- It does not close the ordering arm (`turned_oddly` with a good packet behind); judging each error at its turn would.

## E0 of the coordinator's plan (2026-12-28; read, not proved): option R

- `on_datagram_b` already splits: `arrive` (bytes counted, clock: once a datagram) then `on_counted_all_b` (one pass over `packets` and one `error`;
  it takes the datagram's length and counts nothing). Its ensures need no change for a pass to be run again.
- Every pass must open with the datagram's first keys and largest numbers (`read_against` reads against the acts before the datagram), and keep the
  first packet's DCID. Then the passes are one walk, judged in turn.
- To watch: `on_counted_all_b` asks `old(bud)` and memory per pass (`m_new_path`, `c_gate`); it runs `ask_moved` per pass.
- `gate_spec` reads the length, so a pass may not be run through `on_datagram_b` with length 0, as `receive_mid_kp`'s refeed is.
- Plan items already done: arm F (b238682cf, merged). Arms W, G, O belong to close-opened.

## Handover at the usage limit (2026-12-28; WIP, nothing here is Ready)

`errors_answered` is still in `assembly::unproved`.

**Done, merged into the branch**
- Arm F: corners2 b238682cf.
- E0: option R ("re-run": the walk stops at the first packet in error; if the gate drops it, a further pass runs from behind it). Read, not proved.
- E9: `whys::before_error` counts only a packet in error behind. Removes no reachable run from the premise.
- Critic: `shell::critic::second_error` (seeds 0-4).
- After merging E9 and the critic only `critic::second_error` and `packets_left` were checked again (dev.sh, seed 0). Whole shell seed 0 and
  `cargo test` were not run on the merged tree.

**WIP, patches in `cl-close-errors-wip/`, not in the tree:** arm E in quic (E1-E4 and some callers). Its `h3s_rx` and `h3s_kp` do not verify.

**Left**
1. quic: `h3s_rx`, `h3s_kp`, `h3s_glue`, `pipeline`, `conn_on`, `conn_fed`, `compose`, witnesses; the two tests in `crates/quic/tests/pipeline.rs`
   that expect the old behaviour; extend `docs/rca/2026-12-26-walk-before-the-gate.md`.
2. quictls follows the passes (E5, E6); shell (E7, E8). quic, quictls and shell move in one commit.
3. Delete `errors_answered` (`lemma_errors_all`, `lemma_unproved_boot`, `critic/premises.rs`, docs). Arms W, G and O are close-opened's and are
   needed first too.

**Next step:** `git apply --3way --exclude=docs/areas/cl-close-errors.md docs/areas/cl-close-errors-wip/arm-e-quic.patch`, then make `quic/h3s_rx` and `quic/h3s_kp` verify.
