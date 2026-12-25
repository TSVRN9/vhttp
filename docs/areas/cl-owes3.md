# cl-owes3: `asleep_ok` over the lives (brief R10)

| Row | What | State |
|---|---|---|
| mm-stream-held | MM-101, `kept_back` in `able` for `Duty::Stream` | done |
| mm-held-records | MM-102, `tracked` and `too_small` in `may_go`, `Duty::Probe`, `ack_room` | done |
| (none) | MM-148, `may_reach` by the room of the path the datagram goes to; MM-149, the probe timer by the amplification limit alone | done |
| owes-lift | each duty over the lives | open |
| mm-left-path | `owes_left` over the lives | open |

RCA: docs/rca/2026-12-25-room-of-another-path.md. Accepted and refused histories: `crates/shell/src/critic/held.rs`.

## quic's gates and the statement's words for them

| quic | master |
|---|---|
| `send_room_spec`: the congestion window | `flight_bytes` against `cc` in `room_on` |
| `send_room_spec`: `burst_sent`, of the connection | `burst(.., true)` |
| `send_room_spec`: `records_total < N_DATA` | `tracked` |
| the path's amplification budget | `roomy`; `may_answer` for what needs no window |
| `path.dcid is Some` | `cid_for`, `mute` |
| `mtu_failed_spec` | `too_small` |
| `dat_piece_spec`: a piece of 256 bytes or a free slot of four | `short_run` in `kept_back` |
| `new_ok_spec`: fewer than 64 ranges | `gap_run` in `kept_back` |
