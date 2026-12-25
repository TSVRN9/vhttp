# cl-owes3: `asleep_ok` over the lives (brief R10)

| Row | What | State |
|---|---|---|
| mm-stream-held | MM-101, `kept_back` in `able` for `Duty::Stream` | done |
| mm-held-records | MM-102, `tracked` and `too_small` in `may_go`, `Duty::Probe`, `ack_room` | done |
| (none) | MM-148, `may_reach` by the room of the path the datagram goes to; MM-149, the probe timer by the amplification limit alone | done |
| (none) | MM-150, the idle end with the PTO backoff; MM-151, no reading owed past a stream's end; MM-152, a probe's datagrams in the burst | done |
| owes-lift | `Settle`, `Tls`, `Read`, `Fin` over the lives, at every wait the open connection outlived (`master::rests`) | done, for a client at one address |
| (none) | MM-153, nothing that sends is owed with no packet number left; MM-154, a 1-RTT timeout waits for the handshake at any clock | done |
| owes-lift | `Probe` of 1-RTT over the lives (`home_probe.rs`, `home_road.rs`; quic's api_spec/road.rs) | done, for a client at one address |
| owes-lift | `Done`, `Retire`, `Stop`, `Data`, `StreamData`: sent until acknowledged (`home_retires.rs`, `home_streams.rs`; quic's h3s_credit.rs, streams/told.rs) | done, for a client at one address; the credit duties under `params_ok` |
| (none) | MM-155, no credit owed for bytes past a stream's end; MM-156, none past 2^62-1 | done, docs/rca/2026-12-25-credit-past-the-end.md |
| owes-lift | the other duties | open |
| mm-left-path | `owes_left` over the lives | open |

RCA: docs/rca/2026-12-25-room-of-another-path.md. Accepted and refused histories: `crates/shell/src/critic/held.rs`.

## quic's gates and the statement's words for them

| quic | master |
|---|---|
| `send_room_spec`: the congestion window | `flight_bytes` against `cc` in `room_on` |
| `send_room_spec`: `burst_sent`, of the connection | `burst_most` |
| `send_room_spec`: `records_total < N_DATA` | `tracked` |
| the path's amplification budget | `roomy`; `may_answer` for what needs no window |
| `path.dcid is Some` | `cid_for`, `mute` |
| `mtu_failed_spec` | `too_small` |
| `dat_piece_spec`: a piece of 256 bytes or a free slot of four | `short_run` in `kept_back` |
| `new_ok_spec`: fewer than 64 ranges | `gap_run` in `kept_back` |

## How the lift goes

`life_ok` judges a wait by `h.take(at)`, the history as it was then. The run cut at the wait's view is a server's run of that history with the
same lives (`cut_run::lemma_cut`, `lemma_cut_lives`), so every lemma on the end of a run (`home_*`, `settling`) holds of the wait as it stands:
`resting::lemma_cut_home` hands a proof the cut run and the client's one address. A duty proved is added to `master::lifted`, and its lemma to
`resting::lemma_duties`. The critics are in `critic/rests.rs`.
