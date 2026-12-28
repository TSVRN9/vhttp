# cl-conduct

Rows: mm-theirs-inline closed (docs/rca/2026-12-26-reason-after-the-close.md), mm-close-late closed
(docs/rca/2026-12-28-no-error-after-a-violation.md). mm-stop-told closed (below). For mm-slow-handshake and mm-path-backoff
see docs/carryovers.tsv.

mm-close-late: `master::closes_quiet` is what a statement can ask of the code; the RCA says what it cannot.

mm-stop-told: `master/leave.rs` states it, `served.rs` lifts it from the run (`Server::part` marks a view where every
client is told), `lib.rs` carries the clock reads through the stop's phases (`phase_timed`, `turn_timed`). No server code
changed and no bug was found. Left: row mm-stop-waits.

A stop that excuses a repeated close after the client's CONNECTION_CLOSE (`tls_stop_at`, `h3_stop_at`) must now come in the
turn that took that packet in (`same_turn`). Before, a server could drain in silence and answer turns later (RFC 9000
§10.2.2). No server code changed: ours justifies a repeated close by a frame alone (`broke_first`).
