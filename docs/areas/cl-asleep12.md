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

With its owner: asleep11 has `owes_wide` of a moved client; asleep13 has `went_still`, `asked_path`, `told_retire_again` and
the moved client's packet count (arms of `shut_silent::unshown`; asleep10 is done, Ready 71b7ff542).

This branch's, not done:

- `token_came`, the last arm of `unshown` that the reset work touches. Its producers are draining connections
  (`over_why::lemma_drain_told`, `gone_told::lemma_logs_gone` by `token_end`), and a draining one with no CONNECTION_CLOSE of
  the client's has a `Reset` now (`drain_told`), so those are `closed_by_them` and `ending`. What still needs the arm: a
  connection `Closed` after it drained by a token, whose logs show only the token (`gone::over_told`'s `token_end`). No view
  there is Draining, and `gone::state_told` does not say that there was one. Route: a flag of `gone::Else` for "drained at
  an earlier view" that `over_told` asks beside `token_end`, with `drain_told` giving `was_reset` at that view.
- `Close` of a connection that is no longer open and does not drain, with **no close sent**: closing, with a client that
  moved (`uses_held::close_held` wants one that stayed) or no packet number left, or closed.
- `Wake` of a connection that is not open, but for the Closed queued one (`cl-closedwake`).

## The width of `reset_shut_ok`

It asks `shut_from`: a reason to close that an RFC gives, and no live act since. An open connection with a reason the server
MAY close for, not acted on yet, meets that too, and the acts cannot tell the two apart. The history: a datagram whose
packet has a MAY error (say a NEW_CONNECTION_ID that contradicts an earlier one, §19.15), behind it a frame that retires ID
`s`, and whose last 16 bytes are the token of `s`. A server that closes at the error never retired `s` and records the
`Reset`. One that passes the error over processes the frame, retires `s` and must not. Both have the same acts up to the
`Reset`: the `Opened` of that packet, and nothing owed yet. `must_close` in place of `close_known` would refuse our server
where it closes for a MAY reason, and asking for the CONNECTION_CLOSE would refuse one the amplification limit holds back.
In a later datagram the width needs a server that did nothing live at all in between.

## The `Tick` arm of `order_left` (row mm-quits-settled, the half of a client that stays)

Its one ground was `shut_ticks::went_silent`: the datagram that has the server close, retires the client's ID and is its
stateless reset. It is recorded as `Act::Reset` now, so `drain_told` refutes the view (`shut_ticks::lemma_view_unsaid`).
`went_silent` is gone and `order_left` asks only of a client that does not stay (mm-rec-paths). Tightening only.

## Checked (at 0e0fa1df8)

Seeds 0-4 on the changed modules and their direct users in `quic`, `quictls` and `shell`, `cargo test`, and the cheap
gates but `carryovers`, which fails on e8b4df42b's subject, as on the base (cl-asleep9). No crate was run whole, and
`verify.sh` was not run.
