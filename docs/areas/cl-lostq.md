# cl-lostq: row moves-lost-queue (closed)

## Built
- `Units::drain` takes all of a slot's queued records (`units_g/transmit.rs::drained_to`: a chain of admitted unit steps), and
  `server::transmit_touched` calls it before every transmit, in both halves of a turn and in `part`.
- A send keeps the queue empty (`quictls::api_spec::qs_step::transmit_step`, `quic::api_spec::h3s_compose::h3s_step_transmit`,
  `ConnApi::poll_transmit`): a full table of packets sent gives up a record only when nothing waits, and the pump step of the
  same round takes it (`conn::rec_room::free_one_b`).
- `theorem::sent_ok` says no record waits before the sends or after them; `settled::clocked_ok` that none waits in any slot at a
  clock read (`lemma_flushed_empty`, from `flushed`).
- `uses_rest::again_owed`, so `lives_asleep_rest`, assumes an empty queue no more. `moves::lives_asleep` had no such conjunct;
  what made it false here was the queue at a clock read.
- RFC 9000 §13.3 is read as: what an acknowledgment read has found lost is taken in before the server sends.
- `count_record`'s step relation is `quic::api_spec::conn_record` (`conn_counted` is the bytes a path counts).

- `units::sat_Units` now takes a connection with no record waiting, as `accept` gives (`Units::transmit` requires it).

## Cost rulings
- `quic::api_spec::mem_ask::m_c_load()` is 0x8F0 (was 0xA00), so that two drains a turn fit; `m_turn` includes `2 * m_drain()`;
  `TURN_MEM` is 951,248,197 and `MEM_TOTAL + TURN_MEM` 2,367,489,349 (lower than before). `cost_ok`'s form is unchanged.
- `theorem::x_two` and `x_half_max` include `x_drain()`.

## How others do it
quiche (`recovery`, `on_ack_received` and `detect_and_remove_lost_packets`) processes every acknowledged and lost packet in one call, with
no count cap; lost frames are queued for the next send. quinn was only read in part (file truncated): not confirmed.

## Handed over
`scripts/ready.sh origin/phase-srv-int` passed at 3bb34eea2 (all three crates on five seeds, gates and tests).
