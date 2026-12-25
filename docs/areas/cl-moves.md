# cl-moves: clause E6 over the lives

What this branch did for row `moves-lift` (brief R12): `master::moves` for each life, from `asleep_ok` of the lives.

## What changed in the server

A turn whose random draw did not serve costs nobody a turn (docs/rca/2026-12-25-bad-draw-cost-a-turn.md). `waits::no_wait_over` has 204 turns and one more for each bad draw; it was 204 more.

One statement claims less in one corner. `fair::socket_asked` says that of any two turns that did their work, one asks the socket. A backlog turn put off for its draw keeps the backlog's turn, and it no longer counts as
work (`fair::worked`). So of two put-off backlog turns in a row nothing is said. This follows from the ruling: the slot keeps its turn, and the socket waits for it.

## The lift

- `turn_lives.rs`: which slot leads which life at a view of the run, that a slot in use reads the clock in the next turn, and that a bad draw of the run is an `unlucky` one of the history.
- `moves.rs`: `theorem_moves`. Duties are of three kinds.
  - `Tls`, `Read`, `Fin`, `Reply` are owed at a clock read only by a connection in the backlog. Its wait is 204 good turns for each pump that did not finish the duty.
  - `Wake`, `Settle`, `Persist` are owed only by a slot whose timer is due. That is served within 102 good turns.
  - Everything that is sent, and `Control`, is never owed at a clock read.
- The stop adds at most 205 steps in the whole run (`fair::asides_few`). `few_asides` was not enough: it counts them by turns, and `moves` leaves out the bad ones.
- The sum is at most 1020 for each of the clause's `rounds`, below `stall_turns()`, 1024.

## What the final assembly has to bring

`theorem_moves` requires, and nobody ensures yet:

1. `lives_asleep` (session cl-owes3). It is `asleep_ok` **at every clock read, not only when the server really slept**: a loaded server never sleeps. For a connection in the backlog, or with its timer due, the duties of that kind are left out (`keeps`);
   everything that is sent must still have gone.
2. `done_soon` (row `moves-done-soon`). Probably false for `Read` and `Fin` as the code is.
3. No clock read at 2^64 - 1 (row `moves-last-clock`).

That the schedule and the account are of one run (`fair::woven`), that the stop's steps are few (`asides_few`) and `accounted_by` are ensured by `crate::run`.
