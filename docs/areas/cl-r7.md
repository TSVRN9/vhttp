# cl-r7: why and when a connection goes, and how long the server sleeps (E3, E5)

Brief R7 (`gone_ok` and `Wake`). Rows E3 and E5 of [the master theorem](../master-theorem.md).

| Piece | State |
|---|---|
| E5, the ground of every drop | done: `gone_known` in `accounts_proved` (`master/gone.rs`, `gone.rs`, `gone_told.rs`; of the whole lives `blind_gone.rs`) |
| E5, the idle timeout and the handshake's deadline | done of a life with one address: `gone_waited` in `recovery_proved` (`gone_waited.rs`, `home_end.rs`) |
| E3, the wait ends by them | done of the same lives, for every wait of a connection that was open when it began, the last one too: `woken_by` in `recovery_proved` (`master/slept.rs`, `slept.rs`) |
| E5, how long a closed connection is kept (`end_at`) | done at one address of one that ended by itself, for a packet it refused, or for the last packet it took if that was its datagram's first: `gone_kept`, `gone_took` ([cl-wake](cl-wake.md)); else open: row e5-deadlines |

## What is said

- `gone_known`: the last act of a life is `Gone` only if we closed, the client closed, a datagram came that ends in a reset token the client gave, a space ran out of numbers,
  the client asked for a retirement or was challenged or moved (it may be left without a path), it never proved its address, or a deadline had passed.
- `gone_waited`: with one address and none of the grounds of `gone_else`, there is a point after which the connection was not open any more, and at it the time was past `idle_end`, or past the handshake's deadline.
- `woken_by`: a connection was open when a wait began if it worked on after it, or if nothing by then could have ended it (`waits_open`, `gone_else`): the server waits with no Closed connection
  (`at_rest`), and one that closes has sent its close or is held back (`gone_told::lemma_shut_why`).
- `idle_end` reads the times off the acts. `SpecOutDatagram` has no time, so the fold runs over the units, which have it (`idled.rs`, `slept.rs`): no type of quic changed.
- "The current PTO" (RFC 9000 §10.1) is RFC 9002 §6.2.1's period by the round trip as it is now, without the backoff of the probes, in the connection and in `idle_at` and `end_at` (docs/rca/2026-12-26-idle-timeout-that-never-comes.md; it had the backoff in all of them before).

## What refuses what

`critic/gone.rs`: `lemma_dropped_alive_rejects` (a connection alive and well is not dropped), with `lemma_hasty_rejects` (the good run, dropped right after its response, is such a history);
`lemma_dropped_early_rejects` (dropped before its idle timeout). `critic/slept.rs`: `lemma_overslept_rejects`, `lemma_slow_handshake_rejects`, `lemma_woken_late_rejects`, `lemma_last_wait_rejects` (slept on past the end of a silent connection). The good runs satisfy all of it (`lemma_good_gone`, `lemma_closed_gone`).

## Bugs

- A closing period could be over as it began (docs/rca/2026-12-25-closing-from-an-old-clock.md).
- A validated path could take 2^64 bytes in all and then no more, as the count of what the amplification limit allows went on after the limit was lifted
  (docs/rca/2026-12-25-validated-path-had-a-limit.md).

## For R10

`gone_told::lemma_timer_after` and `gone_waited::lemma_slot_waited` turn `v_deadline_passed` of a slot into the acts; `slept::lemma_slot_wakes` does the same for the wait. What `Duty::Wake` still needs is
in row owes-lift.
