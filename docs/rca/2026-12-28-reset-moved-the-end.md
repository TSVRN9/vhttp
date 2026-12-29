# A stateless reset moved the end of a connection that was closing (C6)

- **Defect**: `Lifecycle::enter_draining` set the end to three PTOs from now, from Closing as from Open. A connection that had closed at `t` and got the client's stateless reset at `t + d` was kept until `t + d + 3 PTO`. RFC 9000 §10.2.2, of a
  closing endpoint that hears that the peer is gone too: "In this case, the draining state ends when the closing state would have ended. In other words, the endpoint uses the same end time". The reset (`conn/app.rs`, `drain_on_reset`) is the one way
  in: a closing connection reads no packet's CONNECTION_CLOSE (`on_frame_still_b` requires Open; `conn_rx_ended`: only an open connection drains by one). One reset per connection could do it, as a draining one keeps its end.
- **Fix**: from Closing only the phase changes; from Open the end is three PTOs from now, as before.
- **Escape**: three layers said what the code did. The `ensures` of `enter_draining` and the unit test `draining_silent` (which asked for 3005 where the closing state ended at 3000) had the new end; `shut_went` and `shut_now` took "the phase
  changed" for "a period began"; and in the shell the comment of `gone::kept_till` ("the draining period is then counted anew") and row e5-deadlines wrote it down as a limit of the proof. Nobody held it against §10.2.2: the sentence has no
  MUST, SHOULD or MAY of its own, so no quote and no requirement asked for it.
- **Class**: C6 (a statement that a bad server meets): it was written from the code.
- **Catch**: `shut_went` and `shut_now` ask that a connection that is not open keeps its end; they are in the step of every call, up to quictls's `conn_shut`. The old behaviour is refused by `lifecycle::lemma_moved_end_rejects` and
  `rfc_resets::lemma_reset_moves_end_rejects`; `tests/reset_while_closing.rs` runs it through the connection.
- **Statement**: `master::end_at` never moved: the end is fixed by the first act after which the connection is ending, and `asleep_ok` (`due_at`) refuses a wait past it. But that is `act_ok`'s, not proved of the lives. Of what is proved of them,
  `recovery_proved`, nothing bounds the end from above: row cl-pathfix-end-upper. From below it had an excuse made for this bug: `gone_kept` and `gone_took` let a server forget an ended connection at once when any datagram had ended in a
  token the client gave. That excuse is gone (`critic::gone::lemma_forgot_at_reset_rejects`): a reset begins a draining period (§10.3.1 MUST) or leaves the end of the one there is.
- **Evidence**: before the fix `a_reset_does_not_move_the_end_of_a_closing_connection` failed with the end at 3222000 for 3172000, the reset having come 50 ms after the close.
- **Sweep**: the other writers of the deadline: `enter_closing` acts from Open alone (the first error wins), `on_recv_closing`, `on_close_sent` and `on_timeout` keep it.
