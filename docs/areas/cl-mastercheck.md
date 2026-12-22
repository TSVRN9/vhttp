# cl-mastercheck: the critic of the master theorem

Is the statement `Server::turn` proves enough to conclude "this server follows the RFCs, within bounds"? Each finding is a
Verus lemma in `crates/shell/src/critic/`: a history the statement accepts and should not (or the reverse).

## How a finding lives

1. Open: a lemma shows the bad history accepted; `critic::lemma_open_findings` calls it.
2. Fixed: the fix makes that lemma fail to verify. It goes, and a `*_rejects` lemma over the same history takes its
   place, so the hole cannot come back.

## Findings against `theorem::server_ok` and `Server::turn`

| id | What the statement allows | Lemma | RFC | State |
|----|---------------------------|-------|-----|-------|
| MC-1 | A server that never answers. `Unit::Dropped` and `Unit::Deferred` take any `pool`, not the turn's `Rand`: all zeros is always starved, so any datagram for a connection or a new one may be dropped, from any state on. No unit is ever obliged to run (no timer, pump or transmit). | `silent::lemma_silent_deaf`, `lemma_stop_dead`, `lemma_silent_turn` | 9000 §13.2.1, 9114 §4.1 | open |
| MC-2 | `run_ok` leaves the first view's `route`, `timers`, `backlog`, `last_now` free: with invented reset tokens not even Version Negotiation is owed. `booted` omits the table too. | `silent::lemma_silent_mute` | 9000 §6.1 | open |
| MC-3 | A `Recv`'s `now` is unrelated to the clock. Timer and pump units' `now` is as free and leaves no trace in the history, so a deadline may be "reached" at any moment. | `silent::lemma_time_is_free` | 9000 §10.1 | open |
| MC-4 | Every client Initial may be refused, without load and without reason: `accepted_ok(.., None, ..)` holds of every datagram, so `allowed_refuse_err` beside it says nothing. | `frames::lemma_every_initial_refused` | 9000 §5.2.2 | open |
| MC-5 | A timer or pump unit may give its connection any peer addresses (`addrs` is not framed): the next transmit goes to a host that never sent anything. | `frames::lemma_timer_readdresses` | 9000 §8, §9 | open |
| MC-6 | Any unit but `Observe` may set `last_now` back, empty `backlog`, and set `mem`, `size` and the slot's timer: `units_frame` omits them. A clock can run 1000, then 5. | `frames::lemma_clock_runs_back`, `lemma_timer_unwinds` | - | open |
| MC-7 | The cost bound is a constant of about 1.4e17 ticks (over 4 years at 1 ns); its `d` and `log n` terms are under 1/500 of it, so a turn quadratic in its bytes fits. And `n` is the number of slots (`view_ok`: `size == slots.len()`), not what the connections hold. | `cost::*` | - | open |

Read, not yet lemmas:

- MC-8: `server_ok` hides its run in an existential, chosen anew at each turn: nothing says a later turn's run extends an
  earlier one's, and `timers_armed`, `woke_ok`, `mem_len` speak of the closed `Server::view`, not of that run.
- MC-9: a unit's `rnd` is not tied to the history's `Rand` events: connection IDs, the TLS random and the ephemeral key
  may be constants (RFC 9000 §5.1, §10.3; RFC 8446 §4.1.3, C.1).
- MC-10: the response in `shell_answered` is any response; `StaticHandler`'s ensures does not reach the statement.
- MC-11: memory (`MEM_TOTAL`) and cost are `turn`'s ensures and not `server_ok`'s; `MEM_TOTAL` is
  102 * 25.4 MB + 16 MB, about 2.6 GB.

## Plan

1. Findings on what exists; report each to cl-live. 2. Read the connection relations against the RFCs (TLS, QUIC, HTTP).
3. What boot, `crates/os` and `main` add. 4. The witnesses: a full good run (handshake, GET, response, close) and a bad
run per clause. 5. Check each fix and the new `master.rs` the same way, clause by clause.
