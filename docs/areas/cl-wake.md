# cl-wake: the deadlines of a connection, exactly (E3, E5)

Rows mm-wake-backoff and e5-deadlines. Follows [cl-r7](cl-r7.md).

| Piece | State |
|---|---|
| `due_at` and `gone_ok` with the PTO's backoff | done (MM-180, docs/rca/2026-12-26-current-pto-without-backoff.md) |
| how long a closed connection is kept | open: row e5-deadlines |
| `waits_until` without the backoff | open: row mm-path-backoff |
