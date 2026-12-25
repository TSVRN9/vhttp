# A closing period that began before the call that began it (cl-r7, 2026-12-25)

- **Defect**: when HTTP/3's step inside `pump_backlog` or after a reset candidate closed the connection, the closing period was counted from the connection's own clock, and
  neither call had set that clock: `backlog_step` took no time at all, and `on_reset_candidate` read its `now` only when the token matched. The clock was that of the last
  datagram, timer or send. RFC 9000 §10.2: "These states SHOULD persist for at least three times the current PTO interval"; a connection that had been quiet longer than that
  had a period that was over as it began, so it was dropped with the close not sent.
- **Escape**: each fn ensured its end as `clock + 3 * PTO`, which is true of any clock. That the clock is the call's was ensured by the receive, timer and send paths, and by nobody of
  these two: a comment had said that the pump reads no clock.
  Found stating why a life ends (e5-deadlines): "a closing connection goes at its deadline" needs a deadline later than the close.
- **Class**: C6, a contract that leaves out what its caller takes for granted.
- **Fix**: `backlog_step` takes `now`; it and `on_reset_candidate` bring the clock to it in every arm, by ensures (`clamped`, which is what the other calls ensure).
- **Catch**: a proof. `quic::lifecycle::shut_now`: a closing or draining period that a call began ends after that call's own time (or was closed at the end of time). It is an ensures of
  `close`, `on_datagram` and `on_reset_candidate`, and `quictls::shut::lemma_shut` has it (`conn_shut`) of every call of a server's connection, by the call's own `now`.
- **Evidence**: without the clock line in `backlog_step`'s ensures, `scripts/dev.sh quictls/shut` fails at `lemma_shut_pump`.
- **Sweep**: `lemma_shut` is over `call_at`, which lists every call on a server's connection.
