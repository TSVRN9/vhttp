# cl-moves: clause E6 over the lives

What this branch did for row `moves-lift` (brief R12): `master::moves` for each life, from `asleep_ok` of the lives.

## What changed in the server

A turn whose random draw did not serve costs nobody a turn (docs/rca/2026-12-25-bad-draw-cost-a-turn.md). `waits::no_wait_over` has 204 turns and one more for each bad draw; it was 204 more.

One statement claims less in one corner. `fair::socket_asked` says that of any two turns, one asks the socket, unless the first is a backlog step put off for its draw on the backlog's own turn: the next turn is then the backlog's again, and
asks nothing. The old claim, of any two turns, is false of this code (two such draws in a row). A turn does one unit of work, so no order of turns keeps both: were the turn after a put-off step the datagrams', draws that go bad at each
backlog turn would leave the slot unserved for ever while every other turn is good, which `master::moves` refuses. `no_wait_over` still bounds the wait for the socket: 204 turns and one for each bad draw.

## The lift

- `turn_lives.rs`: which slot leads which life at a view of the run, that a slot in use reads the clock in the next turn, and that a bad draw of the run is an `unlucky` one of the history.
- `moves.rs`: `theorem_moves`. Duties are of three kinds.
  - `Tls`, `Read`, `Fin`, `Reply` are owed at a clock read only by a connection in the backlog. Its wait is 204 good turns for each pump that did not finish the duty.
  - `Wake`, `Settle`, `Persist` are owed only by a slot whose timer is due. That is served within 102 good turns.
  - Everything that is sent, and `Control`, is never owed at a clock read.
- The stop adds at most 205 steps in the whole run (`fair::asides_few`). `few_asides` was not enough: it counts them by turns, and `moves` leaves out the bad ones.
- The sum is at most 1020 for each of the clause's `rounds`, below `stall_turns()`, 1024.

## What the final assembly has to bring

`theorem_moves` requires `lives_asleep`: `asleep_ok` **at every clock read, not only when the server really slept** (a loaded server never sleeps), where what
the backlog or a due timer has in hand is left out (`keeps`). `uses_rest::lemma_lives_asleep` (cl-lift2-moves) proves it from `uses_rest::lives_asleep_rest`,
which is what `assembly::unproved` now asks.

Proved, for any client: an open connection that is not queued owes no `Tls`, `Read`, `Fin` or `Reply` duty at any clock read. It has no work left
(`units::units_inv`), so TLS and HTTP/3 have all that came and no request waits for its answer; a response owed and not written is one for which the master asks
none (`not_cut::lemma_cut_excused`) or waits behind another (`held_back::lemma_ahead_clogs`). One that is queued has these in hand.

Proved too, of an open connection, queued or not (`uses_rest::settled_duty`): no `Control` duty, and once the handshake is complete no CRYPTO data and no probe of
the handshake's packets is owed. The output of every clock read is flushed (`settled::clocked_ok`), and `resting::lemma_control_at` needs of a slot only that
HTTP/3 was fed (`pumped`), not that nothing is queued.

Proved too (cl-close-asleep, `uses_rest::rested_duty`): of an open connection that is not queued, whose client had not moved by then, every duty that
`master::lifted` names, at every clock read; what waits for time (`Wake`) only where its timer is not due. The proofs that held at a wait alone held for no
other reason than that they asked `clocked_ok` of a wait; they ask `settled::slot_waited` of one slot now, which a clock read gives a slot with no work left.

Left in the premise (row moves-lift): the duties `lifted` does not name, and those of a connection that is queued or whose client moved; what waits for time
of a queued one; and those four duties of a connection that is no longer open and shows none of its end.

**Found by reading the code (cl-queued), not by a proof or a run: the premise is false of a queued connection with recovery's queue not empty.** `Duty::Settle(i)` is owed while a packet has
its `Acked` or `Lost` act and no `Counted` one (`master::uncounted`). The acts `Acked` and `Lost` stand where the ACK frame came (`woven::step_acts`), and `Counted` comes with a pump step
(`woven::pump_acts`), one record each (`quic` `Connection::pump_rec_b`, from `backlog_step`, which only `pump_backlog` calls, and from `free_one_b`, when the table of packets sent is nearly full). A datagram's unit receives and does not pump (`units_g::dgram`,
`g.q.receive`). So after an ACK the next clock read can find the connection in the backlog with a packet uncounted; `able` has no condition for `Settle`, and `moves::keeps` has it in hand only
where the slot's timer is due. The same queue holds what lost packets carried until its record is pumped, so a sent duty (`Stream`, `Done`, `Retire`, ..) whose packet was lost may be owed there too,
if the window has room. To rule on: `keeps` takes these of a queued connection, and `theorem_moves` then needs their count of pumps, up to one for each record (`MAX_RECORDS`, 1024),
where `master::rounds` has 1; or a pump step takes more records.

No premise any more: `done_soon` (docs/areas/cl-soon.md), `replies_due` (docs/areas/cl-replies.md), that no clock read is at 2^64 - 1.

That the schedule and the account are of one run (`fair::woven`), that the stop's steps are few (`asides_few`) and `accounted_by` are ensured by `crate::run`.

Checked at 9f1c6893a: `shell` whole on seed 0; the changed modules and their users on seeds 1 to 4; the gates of `scripts/ready.sh`, and the tests of shell and os.

Checked at d9ee9e389 (cl-lift2-hs merged in): quick.sh on the changed modules of quic and shell, and the cheap gates. Not run: whole crates, five seeds.
