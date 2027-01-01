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

## What is still open

`moves::keeps` is unchanged, so `lives_asleep_rest` is not yet narrower. It needs: every turn of a queued connection flushes and sends what
the flush handed on.
