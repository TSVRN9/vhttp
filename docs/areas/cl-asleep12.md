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
