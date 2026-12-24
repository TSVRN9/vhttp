# cl-fed: what TLS and HTTP/3 were given and gave, of the server's own lives

Clauses C1, C3, C4, A1, A3, E2 of `master::accounts`, and `h3_seen` of the acts. Builds on phase-cl-tlsens (C2).

## Plan

1. `h3_seen` of the acts is HTTP/3's state.
   - quictls: a call moves the streams by the frames of the packets it entered in the log, each once and in order (`qsg/got.rs`:
     `took_logged`, `streams_took_log`). The frames are a fold of the log's own new entries (`got_frames`), so no choice of packets is
     left free, as `reads::unit_took`'s was.
   - shell: the lives get their `Read` acts, by the fold (`exact::acts_next`): after a unit's other acts, one for each stream of the
     client's that HTTP/3 has read further of, or to its end, in the order of their IDs.
   - then `h3_read` of the acts is `h3s_read` of the connection, and `read_bytes` are h3's own histories.
2. A1 (`Act::Read`), then `Act::Reply`, A3 and E2.
3. C1, C3, C4.

## Decisions

- **The acts of a unit end with its reads.** HTTP/3's pump runs last in every call, on what the call's packets carried, so a read is
  never of a byte that a later act received. Between two reads of one unit no order is observable: each is of one stream.
- **`Read` says the new total of a stream, once a unit.** `read_ok` asks that each read adds a byte or the end.

## Done

- **`h3_seen` of the acts is HTTP/3's state** (shell `h3_run.rs`), at every view of a run, for every open connection and stream:
  `lemma_seen_run` (`seen_of`: `h3_read` of the acts is `h3s_read`; `req` and `uni` of `h3_seen` are the bytes h3 holds, `v_req_hist`
  and `v_uni_hist`), from the invariant `h3_told` (`lemma_h3_upto`), which also says that a request has a `Reply` act exactly if
  something was written on its stream. `lemma_reads_run`: every read of every life is one `read_ok` allows. Critic: `critic/reads.rs`.

## Left, exactly

- **The closing step.** `h3s_read` is said of open connections: the step that closes takes the streams, so what HTTP/3 read in that very
  step has no `Read` act, and a response written in it no `Reply` act, though it is in `l.out`. D1 and D2 judge a close by what was read
  up to it, so they need those reads; so does `answered` for such a response. Wanted from quic: that at a close `h3s.heard` of
  each stream is still the first bytes its frames carry, and an end only a FIN's. The acts can then be said by `heard`.
- **`h3_seen(..).goaways`** is not `v_goaways()` and is not claimed: it is the GOAWAYs in the bytes sent of stream 3, and h3's are all
  those written to it.
