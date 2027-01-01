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

## What is still open: `lives_asleep_rest` is as narrow as before

`moves::keeps` is unchanged, so the premise is still false of a response of more than 8,192 bytes (row cl-flush-ends).

Of the second missing thing of the plan, by reading the code: a queued connection's step does flush (`H3ServerG::pump`, `pump_core`,
`sweep_flush`, `flush`), and the server transmits the slot it touched. No contract above quic's glue says so: quictls does not export
`pq_call`, and the shell has no lemma that at a clock read every byte handed to a queued connection has been sent (the proofs that a byte
is not owed take `!work_due`). Both are needed before `keeps` may take `Stream`.

Found on the way: a stream we reset still has send room, so `flush` spends one of its sixteen writes, and bytes of its budget, to drop each
write queued for it. With many such entries ahead of a live response, one flush hands on nothing. It ends (7 flushes at most), but that
does not fit the 5 pumps `master::moves` leaves.
