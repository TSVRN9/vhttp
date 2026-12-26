# cl-wake: the deadlines of a connection, exactly (E3, E5)

Rows mm-wake-backoff and e5-deadlines. Follows [cl-r7](cl-r7.md).

| Piece | State |
|---|---|
| `due_at` and `gone_ok` with the PTO's backoff | done (MM-180, docs/rca/2026-12-26-current-pto-without-backoff.md) |
| the closing period of a connection that ended within a packet: `ended_for` | done (MM-181, MM-182, docs/rca/2026-12-26-closing-packet-cut.md) |
| a life's last wait: `waits_open` in `woken_by` | done (MM-183): of a connection that nothing had ended the wait has its bound, though it did nothing after |
| the clock's last value in `times_up`, `waited_at` | done (MM-184): no clock read is it (`clock_ok`, `lemma_clock_low`), so the ground is gone |
| how long a closed connection is kept | open: row e5-deadlines |
| `waits_until` without the backoff | open: row mm-path-backoff |

## Left of `woken_by`

A wait that the connection did not outlive has no bound where the acts before it have a ground of `gone_else`. One of them is there in every handshake: before a packet follows the client's first
Handshake packet, a close may have been held back by the amplification limit (`unproved`), and the acts do not show a close that was not sent. So the last wait of a client that left in its handshake has
no bound (row e5-deadlines).
