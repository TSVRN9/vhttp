# cl-closedwake: a Closed connection is droppable within the pumps `moves` allows

Branch `phase-cl-closedwake`, on `phase-cl-credit`. Row `closed-wake`.

## What a Closed connection can hold, worst case (from the proved caps)

`conn_droppable` and `h3_droppable` want all of these gone. "A pump" is the Pump unit of the slot.

| held | cap | where proved | freed today | pumps today |
|---|---|---|---|---|
| h3 tracked streams | `H3_MAX_PEER_STREAMS` 100 + `H3_MAX_PEER_UNI` 8 = 108 | `h3::conn::drain::lemma_load_ok` | `drain_h3`, one a pump | 108 |
| CRYPTO receive teardown, 3 levels | `MAX_CRYPTO_HELD` 81919 positions a level, so at most 245757 nodes | `quic::crypto_stream` (`retire`: `td_nodes <= old td_nodes + held`) | `free_some_b`, proved at least one node a call | 245757 |
| CRYPTO send teardown, 2 contexts | `ranges_held + td_nodes <= 536` each | `conn::mem::lemma_ctx_mem` | one step a call | 1072 |
| closed streams (`DeadStreams`) | 111 entries (`max_entries`), `2*ranges_held + td_nodes <= 2058` each, so at most 111 * 2059 = 228549 steps | `streams::dead` (`dead_ok`) | `reap_b`, one entry's root a call | 228549 |
| recovery records | `MAX_RECORDS` 1024, weight at most 2048 | `api::recovery` | counted by the turn's drain unit (up to `2*MAX_RECORDS`), 1-RTT moved by `backlog_step` | at most 2 |
| events, CID updates, reset tokens, 1-RTT ranges | fixed | `retire`, the tail's polls | the tail of the same pump | 1 |

`backlog_step` does one teardown step a call, and a pump does one `backlog_step`. So the proved bound today is about
475,000 pumps (h3 108 beside it). The proofs promise only one node a call; real calls free more (a probe with 64 streams took
66 pumps, docs/areas/cl-credit.md). `moves` allows `Wake` `stall_turns()` = 1024 turns, a queued slot is pumped within 204:
about four pumps.

## The plan

Both relations that the pump already goes through allow many entries at once: `h3_step_drain` asks only that the load falls, and
`qs_retire_step` lets a Closed connection's teardown go. So no new step relation and no change to `slot_droppable`:

1. h3: a `drain_all` that drops every tracked stream (at most 108, a constant cost), in place of the one-stream step.
2. quic: a `free_closed` on a Closed connection that runs `free_teardown` until nothing is pending (an unweighted count of
   steps that falls each call bounds the loop), called from `retire`, so from the tail of the same pump.
3. shell: after the first pump only records wait, which the turn's drain counts; the next pump drops the slot. A bound for
   `Wake` of a Closed queued slot, and `keeps` takes it.

Cost: at most about 475,000 steps of `B_PUMP` = 8192 each, 3.9e9, within `c_qs_unit` = 1.37e11. No bound of the shell's changes.
