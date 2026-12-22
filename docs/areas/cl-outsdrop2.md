# Area: fairness of the server's turn (cl-outsdrop2, clause E6)

What E6 asks (docs/master-theorem.md): no connection is passed over for ever. The code is `Server::turn`
(crates/shell/src/server.rs); the schedule and its theorems are crates/shell/src/fair.rs.

## Plan

| Step | What | State |
|---|---|---|
| 1 | The backlog and the datagrams take turns (cl-outsdrop, 400881be) | offered at a68dd6dc |
| 1b | Merge onto cl-httpgapsh (459d3269): `Server::stop` and `Server::part` as asides of the run, every turn's labels tied (`step_fair`), `wait_turn` keeps both sides' ensures | offered at a68dd6dc |
| 4b | `turns_fair`'s views are views of `server_ok`'s run (`fair::woven`), each with its timers and backlog sound (`view_sound`): a review met the first form with invented views | done |
| 2 | A turn with a due timer serves it, then does one backlog or one datagram unit | in work |
| 3 | A due timer waits for a bounded number of turns too: today the earliest deadline always goes first, and the second unit may arm an earlier one | open |
| 4 | Every socket wait on record (`Seen::asks`), tied to the turns (`carried`, `host::turns_fair`); a turn waits only with an empty backlog and no timer due, past no timer (`fair::sleep_ok`) | offered at a68dd6dc |
| 5 | E6 as one statement: a bound, in turns, on how long any connection waits | open |

## Decisions (step 1b)

- **An aside is a step of the run, not a turn.** `stop` and `part` run between turns and `part` can queue its connection.
  They are steps `Src::Aside`: the ring only grows, whose turn it is stays, the history gains only `Sent` and `Stop`, and a
  step of `part` begins with a clock read and a random pool (its cost is charged to that read: `fair::aside_events`). The
  bounds count turns, so an aside is not counted; it takes nobody's place in the ring.
- **The run holds the server's views, not only its rings**, so what `turn_tied` says of the last turn is kept for every turn
  (`run_fair`, read by `lemma_run_tied` and `lemma_run_hist`).

## Decisions (step 4)

- **The record is read off the call log** (`wire::asks`): each `ppoll` with its limit and the clock read before it, and whether
  the `recvmsg` after it gave a datagram. `Io::recv` promises one more, no longer than its deadline. `got: false` also covers
  a failed call and a datagram whose addresses are no IP ones.
- **With a backlog the deadline given is 0, not the last clock value**: past at any clock read, so "does not wait" does not
  rest on the kernel's clock never going back.
- `host::turns_fair` puts it in `served`: a run of turns since boot (`just_booted`), whose waits are the log's, one for one.

## Decisions (step 2)

- **Order.** Timer, its transmit, then the unit, its transmit, all at the turn's one clock read.
- **Randomness.** `Io::random` fills two pools in one call and the history has one `Rand` event, the first pool's bytes then
  the second's. The timer draws from the first, the unit from the second, always, so no byte has two uses.
- **`woke_ok` is said of the server between the halves** (`Turn::at`). At the end of the turn it holds of the same
  connection unless the second unit worked on that very connection: a datagram's ACK sets the PTO count back to zero (RFC
  9002 section 6.2.1), and the PTO may then be due at once. No order of the two units avoids this without either starving
  someone or changing what `starved` is read against (a timer served second draws against the table the first unit left).
- **Cost.** `x_turn` and `X_TURN` are unchanged. `x_two` is the exact sum of the units' own bounds, and is below `x_turn`.
  It fits because a transmit sends at most quic's `MAX_POLL_DGRAMS` (673) datagrams, not `MAX_POLLS` (1024).
