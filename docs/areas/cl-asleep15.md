# cl-asleep15: `lives_asleep_rest`, after cl-asleep12

Branch `phase-cl-asleep15`, from `phase-srv-int` (d511cb6ca) with `phase-cl-asleep12` (074611067) merged.

## Done

**No `Wake` of a Closed connection is asked.** No server change and no statement change. A Closed connection's teardown is work
(`units::work_due`), so `units_inv` has its slot on the backlog ring at every view, and `moves::keeps` takes `Wake` of a Closed
queued slot. `uses_rest::lemma_closed_queued` says it, `lemma_in_hand` uses it beside `lemma_owed_in_hand`.

A trap met on the way: a lemma that `ensures forall|x| keeps(v, c, Duty::Wake(x))` sent its caller over the cap, because the
goal `keeps(v, c, d)` never matches the trigger. Say it of `d` with `d is Wake` required.

## Checked

`shell/uses_rest` and `shell/assembly` on seeds 0-4, `shell/critic::premises` on seed 0 (`scripts/quick.sh`); `cargo test -p shell`;
`textgate`, `proof-callers`, `conflict-markers`, `stub-gate`, `clean-tree`. `comment-gate` fails on `uses_held.rs` and `carryovers`
on the roadmap's cl-rulings row, neither touched here. No crate was run whole.

## Not done, and what each needs (by reading; nothing here was tried in proof but where said)

- **`Wake` of a `Closing` or `Draining` slot.** `timers_armed` gives `timer_of(v, c) <=` quic's closing deadline
  (`v_timers_cover`). Missing is that deadline `<= master::end_at(.., true)`, an upper bound. No module proves any upper bound of
  `end_at`, `idle_at` of an ended connection or `kept_for`; `gone_kept` and `gone_took` have the lower one, and only of some ends
  (row e5-deadlines). It needs quic's PTO at the closing call tied to the acts' `rtt` there, for every frame that can close.
  A `Closing` slot whose reason the server only may close for is not `ending`, so there `due_at` is its open-connection form.
- **`Close` with none sent, client stayed.** What cl-asleep14 has (`gone_free`, `gone_left`; not in this branch, cl-joinlives merges it)
  leaves one corner: the close is held back, the closing period ends, the slot is `Closed` and still queued, and the client sends
  again before the second pump drops it. `master::bytes_from` counts that datagram, `may_answer` turns true, and `close_wanted`
  has no excuse for a period that is over, so the premise asks a `Close` the server cannot and need not send (RFC 9000 §10.2.1:
  the state is discarded after the period). If so the premise is false of such a run. No test or history was run for it, and
  `master` was not changed: a narrower `close_wanted` (nothing once `end_at(.., false)` is past) would still need the lower bound
  of quic's deadline against `end_at`, which is the previous item's machinery.
- **`Close` with no packet number left** (row close-dry-held): waits for cl-joinlives, which takes cl-asleep13's lapse of a client
  that stayed and used up its numbers.
- **`free_still` with later client data** is the corner above. **`told_retire_again` with two paths** waits for the path branches
  (cl-asleep14's note).
