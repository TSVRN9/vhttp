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
