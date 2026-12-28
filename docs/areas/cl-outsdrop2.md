# Area: fairness of the server's turn (cl-outsdrop2, clause E6)

What E6 asks (docs/master-theorem.md): no connection is passed over for ever. The code is `Server::turn`
(crates/shell/src/server.rs); the schedule and its theorems are crates/shellmodel/src/fair.rs.

## Plan

| Step | What | State |
|---|---|---|
| 1 | The backlog and the datagrams take turns (cl-outsdrop, 400881be) | approved at a68dd6dc |
| 1b | Merge onto cl-httpgapsh (459d3269): `Server::stop` and `Server::part` as asides of the run, every turn's labels tied (`step_fair`), `wait_turn` keeps both sides' ensures | approved at a68dd6dc |
| 4b | `turns_fair`'s views are views of `server_ok`'s run (`fair::woven`), each with its timers and backlog sound (`view_sound`): a review met the first form with invented views | approved at 21b6f55c |
| 2 | A turn with a due timer serves it, then does one backlog or one datagram unit | proved; offered |
| 3 | A due timer waits for fewer than `MAX_CONNS` (102) turns, whatever the others do (`fair::timers_looked`) | proved; offered |
| 3b | A turn's label names a step of `server_ok`'s run (`compose::stretch`) | proved; offered |
| 4 | Every socket wait on record (`Seen::asks`), tied to the turns (`carried`, `host::turns_fair`); a turn waits only with an empty backlog and no timer due, past no timer (`fair::sleep_ok`) | approved at a68dd6dc |
| 5 | E6 as one statement: a bound, in turns, on how long any connection waits (`waits::no_wait_over`) | proved; offered |
| 6 | The shell's half of E1: between turns every connection is as a transmit poll left it that found nothing to send (`flushed`) | proved; offered |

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
  the second's. The timer draws from the first, the work from the second, always, so no byte has two uses. `starved` of the
  whole draw says what it said (every candidate lies in the first pool); the work's own is `work_starved`.
- **`woke_ok` is kept word for word, at the turn's end.** It could fail there only if the work is on the very connection whose
  timer was served: a datagram's ACK sets the PTO count back to zero (RFC 9002 section 6.2.1), and the PTO may then be due at
  once. So after the work that connection's timer is served again if it is due (`Units::on_timer_of`), on the connection IDs of
  the first pool that its first unit left unused. Skipping such work instead would starve that connection.
- **The one turn with no work.** Those IDs must not be among the work's. Both are random, 8 bytes each, so the turn compares
  the pools first and does the timer alone if they share one (`pools_clash`). A third pool would not remove the case.
- **Cost.** `x_turn` and `X_TURN` are unchanged. `x_two` is the exact sum of the units' own bounds, and is below `x_turn`.
  It fits because a transmit sends at most quic's `MAX_POLL_DGRAMS` (673) datagrams, not `MAX_POLLS` (1024).
- **`woke_ok` lost its second way out.** It let a turn off that sent 1024 datagrams. One transmit cannot (673), but a turn has two
  now, so the clause would have let go of turns it used to hold. It is proved without it.

## Decisions (step 3b)

- **A label is worth what ties it to the run.** `pump_ran` gives states for the timer's and the work's units, and with a timer due
  some of them are free: a review met it with a server that took a connection out of the ring, never pumped it and put it back.
  So `woven` now says of the run's own steps between two views (`stretch`): at most one is a datagram's, a backlog step or a
  stopping server's; one of the first two is there exactly if the label says so, one of the third only in an aside; and a backlog
  step is that of the connection named, at the ring's head.
- `ran` takes the place of `extends` in every step's ensures: the longer run, and which turn's steps it adds.

## Decisions (step 3)

- **A slot in rotation, else the earliest deadline.** Earliest first alone gives no bound: the work can arm a deadline long
  past (the PTO of a packet sent before the due one's, once an ACK sets its count to zero), and that goes first. So each turn
  looks at one slot, the next in number (`Server::timer_at`, `fair::slot_at`), and serves its timer if it is due; if not, the
  earliest deadline goes as before. It costs one look at the timer index a turn, and no search.
- The bound counts every turn, also one that did no work (`pools_clash`). It leaves out what `woke_ok` leaves out, but for the
  long transmit, which quic's 673 datagrams exclude: a draw with no fresh connection IDs, and the clock's last value.

## Decisions (step 5)

- **One count, and bad draws priced, not excluded.** In any stretch of `204 + b` turns (`204 * (b + 1)` before cl-moves), `b` of them with a bad draw, a connection
  queued at its start is pumped, no timer of its stays due, and the socket is asked, whatever the other connections do. The three
  bounds of `fair` have each their own exclusion; a server under load for days will meet one, and an exclusion says nothing after it.
- **A bad draw is read off the history** (`waits::bad_draw`): the bytes of the turn's `Rand` event gave no fresh connection IDs, or the
  same one in both pools. No label of the server's enters it.
- 204 is twice `MAX_CONNS`: the last place of the ring, whose length is now part of `units_inv`.
- **Served means dealt with.** A review met the first statement with a server that pumped a connection and never answered its request, or
  never dropped its closed slot. Now the backlog step's own views say it (`units::tail_served`, carried by `stretch`): the next request is
  answered, unless none was due, and a slot whose connection was Closed when the step ended is gone, unless a backlog is left. A second
  review: the views judged are the shell's own calls on that connection, no others, and a closed slot that stays is retired and polled.
- For that the shell's calls after a unit run in another order: `retire` first, then the CID poll. Discarding the Initial keys gives up the
  original DCID; polled before, that update stayed in the log and cost the closed slot one more visit.
- The bound is in turns. What a turn costs is `x_turn` (rule 7), so in work a window of 204 turns is at most `204 * X_TURN`, or `409 * X_TURN`
  while the server stops (`few_asides`); each bad draw adds a turn. In time it is nothing: `Io` promises no speed.
- **Asides are bounded by the turns** (`waits::few_asides`): `crate::run` makes a turn between any two (`fair::asides_apart`), so any
  stretch of the run is at most `2 * turns + 1` steps; a turn and a `part` cost at most `X_TURN` each, `stop`, once in a run,
  has no cost bound of its own.
- Left out, and named in the statement: output, whose clause is E1 (step 6).
- What is left out: the kernel's own queue of datagrams, where the kernel decides, and the clock's last value (2^64 - 1 microseconds).

## Decisions (step 6)

- `Units::transmit` promised a last poll that found nothing, but nothing carried it further. Now `woven` says it of every view of the
  schedule: for each connection there is a step of the run, a transmit poll at the server's clock that returned no datagram, and
  the connection is as that step left it.
- **The poll is a step of the run.** The old `polled_out` had the state before the poll from nowhere; now it is the one the unit's sends
  left (`sends_chain`), and `spent_at` reads both sides of the poll off the run.
- **No unit moves the clock, and each runs at it** (`units_frame`, `on_clock`). A review found that the run's views inside a turn had a free clock, so a poll at a false
  time, when an ACK was not yet due, would have done.
- The poll may be older than the view. What time has released since is the timers' (step 3).
- A transmit step of the run either sends or makes that poll. It could do neither, which let a unit end before it began.
- quic's half stays open and is not this area's: that a poll returns nothing only when a limit an RFC names holds the output back, or
  there is none, and that a limit which time lifts has a timer.

## Decisions (merge with cl-httpgapsh's E5)

- E5's second half, that an ended connection is dropped, was proved for a turn of one unit. In the two-half turn a slot could be dropped by
  the timer's half and taken again by the work's, and "no more is left of it" would not carry over. It cannot: the timer's half drops no slot
  (`dropped::half_left`).
- Its bound counted turns with no timer due; it now counts turns that did their work (`fair::worked`), as this area's does.
- The shell calls `retire` twice: before the CID poll, and after an answer, which may itself have ended the connection. With the first alone,
  a connection ended by its answer stayed unretired until its next unit, which E5's proof had not allowed. `retire` now promises to leave
  a connection that is not Closed as it is, so it takes the place of the Closed check and the cost bound stays.
