# cl-lostq: row moves-lost-queue

## Built
- `Units::drain` takes all of a slot's queued records (`units_g/transmit.rs::drained_to`: a chain of admitted unit steps), and
  `server::transmit_touched` calls it before every transmit, in both halves of a turn and in `part`. It ensures no record waits at the
  transmit's first poll.
- RFC 9000 §13.3 is read as: what an acknowledgment read has found lost is taken in before the server sends.

## Cost rulings
- `quic::api_spec::mem_ask::m_c_load()` is 0x8F0 (was 0xA00), so that two drains a turn fit; `m_turn` includes `2 * m_drain()`;
  `TURN_MEM` is 951,248,197 and `MEM_TOTAL + TURN_MEM` 2,367,489,349 (lower than before). `cost_ok`'s form is unchanged.
- `theorem::x_two` and `x_half_max` include `x_drain()`.
- `fair::work_end` also describes a drain without `due` before the transmit.

## Not done
- A transmit can queue a record itself: a full table of packets sent evicts its oldest as a lost batch of one for an owed probe
  (`recovery::spaces::evict_b`, `probe_owed` and `records_total + 3 > MAX_RECORDS`). That record waits, with the connection queued,
  until the next drain of its slot. So "no record waits at a clock read" is not true of every run, and no ensures says that later polls
  keep the queue empty. (A drain after the transmit too would close it, at the cost of a third drain a turn.)
- `moves::keeps` and `lives_asleep_rest` are not narrowed. To narrow them: either that drain and the invariant "no slot holds a record
  at a turn's end", or `keeps` counting a queued connection with records waiting (one backlog turn now takes all of them) with
  `theorem_moves` showing the bytes go in that round.

## How others do it
quiche (`recovery`, `on_ack_received` and `detect_and_remove_lost_packets`) processes every acknowledged and lost packet in one call, with
no count cap; lost frames are queued for the next send. quinn was only read in part (file truncated): not confirmed.
