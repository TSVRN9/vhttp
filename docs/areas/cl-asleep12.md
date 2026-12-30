# cl-asleep12: `lives_asleep_rest`, the `Close` arms of a connection that is no longer open

Follows cl-asleep9. Branch `phase-cl-asleep12`, from `phase-srv-int`.

## Done

**The reset behind the closing packet** (ruled: the server is right, it never acted on the frames behind the error).

- `master::reset_shut_ok`, a new arm of `act_ok`'s `Act::Reset`: the connection was no longer open when the datagram came
  (`shut_from`: a reason to close that an RFC gives, and nothing live since), and the token is one of an ID it was held to
  (`is_held_to`, the rule of a connection that has ended, `retired_by_end`). `reset_ok` is as it was. Since `is_reset_to`
  is `is_held_to` with more asked, "an ended connection asks `is_held_to` instead" and "or `is_held_to`" say the same.
  The one width beyond a connection the server has already shut: an open one that has a MAY reason and has not acted on it.
  quinn and ngtcp2 stop at the frame in error and so keep the token.
- `quictls`: a datagram that drains a connection shows the token in the logs (`resets::token_held`), one that closed it
  included (`why_known::lemma_drain_known` says what closed it). `exact::reset_now` records `Act::Reset` for each.
- Critics: `critic::client_reset::{lemma_behind_close_rejects, lemma_retired_before_rejects}`.
- No server change.

**No `Close` of a connection that drains** (`drain_told`: it has a `Reset`, or took the client's CONNECTION_CLOSE, so it is
`closed_by_them`). `shut_owes::end_shown` takes any draining connection, and `lives_asleep_rest` asks no `Close` of it.
It covers the close held back on a new path that a reset drops, and the reset behind the closing packet.

**No `Close` once one was sent** (RFC 9000 §10.2.3). `quic` `held::close_done`, a clause of `hs_logged`: a complete
connection that sent a close sent it in a 1-RTT packet. The handshake completes only while the connection is open
(`on_handshake_complete_b` now says so), and no close has gone then. With `uses_initial::lemma_onertt_closed` beside the
Initial and Handshake cases of cl-asleep4 and cl-asleep9, `lives_asleep_rest` asks no `Close` of any space once one went.

## Open: what is left of `lives_asleep_rest`

With its owner:

- asleep10: `asked_path` (the newest challenge to an address has no answer), `told_retire` (of `told_retire_again`: a
  client that sends an ID again with a higher Retire Prior To), `token_came`. Arms of `shut_silent::unshown`.
- asleep11: `owes_wide` of a client that moved.

Nobody's that the task names:

- `Close` of a connection that is no longer open and does not drain, with **no close sent**: closing, with a client that
  moved (`uses_held::close_held` wants one that stayed) or no packet number left, or closed.
- The other arms of `shut_silent::unshown`: a space at `spent_count` that is not `spent`, and `went_still` (the idle
  timeout, or a close no RFC demands).
- `Wake` of a connection that is not open, but for the Closed queued one (`cl-closedwake`).
- Of an open connection, what the premise's text lists as not in hand.

## The `Tick` arm of `order_left` (row mm-quits-settled, the half of a client that stays)

Its one ground was `shut_ticks::went_silent`: the datagram that has the server close, retires the client's ID and is its
stateless reset. It is recorded as `Act::Reset` now, so `drain_told` refutes the view (`shut_ticks::lemma_view_unsaid`).
`went_silent` is gone and `order_left` asks only of a client that does not stay (mm-rec-paths). Tightening only.
