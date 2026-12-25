# Two ways to refuse a client: one lawful and forbidden, one unlawful and let through (MM-134, MM-135, cl-recv, 2026-12-25)

Found by proving, over the server's own lives, that a datagram that opens a connection gets one or a Retry (`begun_ok`).

- **Defect**
  1. MM-134, too strict. `received_ok` lets a server with 64 handshakes in progress refuse a client (RFC 9000 §5.2.2), and counted a handshake as over once TLS was complete. A client's Finished with more
     CRYPTO data beside it completes TLS and is an error (RFC 9001 §4.1.3): the server closes that connection, never sends HANDSHAKE_DONE, and counts it as in its handshake for as long as it keeps it closed. With 64
     of those its refusal was unlawful to the statement.
  2. MM-135, too weak. `first_view` said nothing of `stop`. A run whose first view was asked to stop already, with no `Stop` event in its history, met `run_ok`; `took` then asked for no connection ever.
     `boot` sets `stop: false`, so ours was never such a server, but the statement a reader trusts let one through.
- **Escape**: (1) `received_ok` was not proved, and no critic asks of a lawful refusal whether the statement allows it. (2) The clause on taking a client was proved over the views, with `stop` read off the view
  (`has_room`); nothing tied the view's `stop` to the history.
- **Class**: C6, a state that no statement covers; and a free field of a witness (docs/rca/2026-12-23-free-witness-closes.md).
- **Fix**: `unfinished` counts a connection until its client was sent HANDSHAKE_DONE, which RFC 9001 §4.1.2 makes a server send at once, and `Duty::Done` holds an open one to it. `!s.stop` in `first_view`.
- **Catch**: `begun_ok` is a conjunct of `accounts_proved`, over the history and the lives alone, so a reason to refuse that the history does not show fails the proof. `begun::lemma_stop_asked` ties every view's `stop` to a `Stop` event.
  The remaining fields of `first_view`: slots, timers, backlog, route and the clock were said; `cfg` and `hist` are in `run_ok`; `size` is the shell's own measure, which no clause on a client reads.
- **Evidence**: `critic::begun`: `lemma_untold_counts_rejects`, `lemma_told_counted_rejects`, `lemma_unopened_rejects`, `lemma_stopped_at_boot_rejects`.
