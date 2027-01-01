# cl-asleep30: `lives_asleep_rest`, response bytes over 8,192

## Part 1: a flush passes over writes with no room

The plan asked for a proof that fewer than 48 queued writes can be blocked. That is false: answers to CONNECT alone fill the connection's
send budget, and about 80 of some 91 queued writes then have no room. A response with room behind them got none of the sixteen writes of a
flush (docs/rca/2027-01-01-blocked-writes-ahead.md; test `blocked_writes_hold_nothing_back` fails on the code before).

`H3ServerG::flush` now gives an entry with no room (`ConnApi::stream_room` 0) no write and no bytes, moves past it and looks at each entry
at most once for that. Contracts:

- Stronger: **any** queued entry that can go makes `pq_left` fall (was: one of the first sixteen).
- `x_flush()` grew by the room queries and by a pass for each of `H3S_PENDING_CAP` entries; it is `0x85DF_B480`.
- `pq_rr_flush` changed form: a flush tries the first `F_CALLS` entries **or more**, and the entries it did not reach move forward by as
  many as it tried. `lemma_rr_live`, `lemma_rr_bound` and `lemma_h3s_rr_calls` are stated as before.

This also answers the first missing thing of the plan (a write that can go stays able to across flushes that move nothing): one flush now
moves something if any queued write can go.

## Part 2: out of the premise, every owed byte of a stream that has no write that can go

`held_duty` took a byte out of `lives_asleep_rest` only where no write of any stream could go (`!h3s_flush_due`). The proofs needed that
of the stream in question alone (`quic::h3s_new::lemma_room_why`, `h3s_sent::lemma_last_kept`), so the condition is now
`!h3s_write_due(v, id)` (`h3_server_api`): the premise no longer asks the server to keep in hand a byte of a stream whose writes have no
room, or that has none queued, while other streams' writes wait. Every lemma on the way asks less than before; none concludes less.

## What is still open

`moves::keeps` is unchanged, so the premise is still false of a response of more than 8,192 bytes (row cl-flush-ends). What is left of
the case: an owed byte of a stream whose own write can go, of a queued connection that no input waits for, and any owed byte while input
waits (`v_has_backlog_spec`, where HTTP/3 has not read all that came and `fed` is not to be had).

Before `keeps` may take the first, the step that pumps the connection must be shown to send something:

- quic: one `flush` gives the stream's write its turn. It need not: the turn can be the seventh flush behind 101 queued writes, and the
  room of a stream that holds no buffer can go to one before it. The premise allows about five pumps with nothing sent.
- above quic's glue: no contract says a pump moved anything (`pq_call` is not exported by quictls).
- shell: that what the pump handed on left by the next clock read.

A queued connection's step does flush and transmit (`H3ServerG::pump`, `pump_core`, `sweep_flush`, `flush`); writes of reset streams are
not in the way (`sweep` drops them first).
