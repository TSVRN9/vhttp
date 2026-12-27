# What the end of a life may be was left open (MM-183, MM-184, MM-185, cl-wake, 2026-12-26)

- **Defect**: in the statement, not in the server. The clauses proved of the server's own lives let a bad server through at a life's end. MM-183: `woken_by` bounded a wait only if the connection worked on after it, so a server could sleep for ever
  on a connection that then did nothing. MM-184: `times_up` and `waited_at` took the clock's last value for a ground, a value that no clock read has. MM-185: `gone_known` was met by any CONNECTION_CLOSE, so a server could close and forget the connection
  at once (RFC 9000 §10.2 has it kept for three PTOs).
- **Escape**: each stood in row e5-deadlines as what was not proved yet, and each has its clause in `gone_ok` or `due_at`, which nothing of the lives was proved to meet. The critics had dropped connections that were alive, none that had just closed.
- **Class**: C6, here of the kind that says too little: an excuse ("it had closed", "it did nothing after") that a server can always take.
- **Fix**: `waits_open` (the wait of a connection that nothing had ended has its bound, whatever follows); the ground is gone from the two specs; `gone_kept` in `recovery_proved`, with the first close tied to the time of the end.
- **Catch**: `critic::slept::lemma_last_wait_rejects`, `critic::gone::lemma_forgot_soon_rejects`, `lemma_hasty_kept_rejects`.
- **Evidence**: with `gone_known` and `gone_waited` alone the history of `lemma_forgot_soon_rejects` was accepted: its close is a ground of both (`gone_else`).
- **Sweep**: the other excuses of `gone_else`: the client's close and a packet or TLS call that ends the connection (of a packet that was refused, and of the last packet taken, the first of its datagram, since `gone_kept` and `gone_took`; the rest is row e5-deadlines (1)), several addresses (row mm-rec-paths), and `unproved` in `waits_open` (the same row, (4)).
