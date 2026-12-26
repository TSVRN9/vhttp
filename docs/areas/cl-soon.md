# cl-soon: what a connection received is used soon

What this branch did for the rows `moves-done-soon` and `moves-last-clock`: `moves::theorem_moves` (clause E6 over the lives) requires neither any more.

## What changed in the server

- A backlog step reads 8,192 bytes of one stream (`B_PUMP`), not 4,096: docs/rca/2026-12-26-crowded-stream.md. `rounds` is as it was, and a step still costs a fixed number at most.
- The clock is held at 2^64 - 2 microseconds: docs/rca/2026-12-26-clock-last-value.md.

## How `done_soon` is proved

Each duty has a number that no call of the connection raises and each pump lowers. So the pumps are no more than the number at the start.

| Duty | The number | Where |
|---|---|---|
| `Read`, `Fin` | the deliveries before the byte is handed over (`turns_left`), at most 1,007 | quic `streams/turns.rs`, quictls `qsg/turned.rs`, shell `soon.rs` |
| `Tls` | a pump takes 8,192 bytes of the lowest level or all there is; two pumps | quictls `qsg/given.rs`, shell `soon.rs` |
| `Reply` | the requests that can be answered before this one (`h3s_ahead`), of which there are at most 100: two pumps each, and one | quic `h3s_once.rs`, shell `replies.rs` |

For `Reply`: a request that came stays until it is answered or refused (`h3s_once`), and one that is gone never comes back. So only requests of lower streams go first, and none of them twice.

## What is left

`replies_due` (row `moves-replies-due`), a premise of `theorem_moves`:

1. The connection did not cut the stream off. When it does, it is for a reason the master allows; that is said of the connection's state and not yet of the acts.
2. At most 100 pumps follow a clock read at which other output waits though nothing holds it back. The first form of the premise, that none waits, is false: writes to streams the client stopped stay queued, sixteen are tried
   at each flush, and a GOAWAY can be the seventeenth. `stopped_streams_do_not_starve` has a client that stops up to 100 of its streams at once and goes on; its other request is answered within 8 steps.

`done_soon` for `Reply` asks at least 100 streams (`params_ok`) and a wide configuration (`params_wide`), both of which `run` has.

Why 100 is expected to be enough, and what a test shows, is in the row: a client gets stream credit back no faster than the queue empties. No proof says so yet. Earlier attempts to starve a request failed for another reason, which misled for a
while: a test that calls `pump` alone never frees a stream or an acknowledged packet. The shell calls `backlog_step` too; use `own_step` in crates/quic/tests/h3_server_g.rs.
