# cl-m2: the bytes that quic's send path and recovery ask for (brief M2 of cl-mplan)

Rows: mem-turn-peak, mem-ask-sites. Base: `phase-cl-mem0`, with `phase-cl-m3` (up to 941ec166a) and `phase-srv-int` merged in.

## Count (2026-12-25)

**192 fns of 192 with a `Budget` done, none left**; 20 of 23 without one (below): every fn of M2's files that takes a `Budget` states what it asks. 20 of them are
`recovery/api_impl.rs`, whose clauses stand on the `RecoveryApi` trait. By file: conn/tx_* 35, conn/rec_* 17, streams/poll 14,
streams/send 6, send_stream 21, sent_store 11, codec_c 18, rec_frames 1, recovery/ 69. On the way, in files of other briefs:
the acked and lost fns of conn/cids, streams/acked, `LocalCids::pending_frame`, `put_varint_c` of h3.

Not in the count: the `ConnApi` clauses (`poll_transmit`, `stream_write`, `crypto_write`, ..), which are M3's. `poll_transmit_b`
ensures `m_c_transmit()`, ready for the first.

## Fns that took no `Budget`

`tools/ask_sites.py`'s own call graph names the fns that may allocate and take no `Budget` ("quiet"). Of those in M2's files the server
reaches 23. Its caller reported a number for each, for review.

- **Done, 20**: they take the `Budget` and say what they ask. conn/tx_build `pad_built take_responses take_path_frames path_packet
  poll_closing_b`; conn/tx_close `close_packet close_packets build_close send_close`; conn/tx_collect `start_frames handshake_done_frame
  make_packet`; conn/tx_commit `commit_datagram pad_initial`; conn/tx_probe `place_ping ping_start`; conn/tx_spec `frame_len try_place`;
  streams/poll `poll_max_data poll_max_streams`. So `m_closing`, `start` and `place` are now sums that Verus proves.
- **Left, 3**: `Streams::stop_sending` and `stop_sending_at` are under `ConnApi::stream_stop_sending`, which takes no `Budget` (M3's trait;
  its caller has `m_c_small`, and two swaps of an entry ask for at most 6 index nodes of 32). `SendStream::reap` pops from trees, and a pop asks for nothing.
- **Not the server's**: tests alone call `SendStream::poll_data` (and below it `poll_data_w retransmit resend_piece send_new push_piece`),
  `on_data_acked` and `on_data_lost` (with `ack_piece drop_prefix`), `range_sets`, `Streams::poll_frames` (with `poll_control poll_resets
  commit_reset_at poll_stops recv_op_at poll_credits poll_streams poll_stream_at`). A witness and tests call `Streams::flush` and `reset`. The server has their `_b` twins. `poll_control` and
  `poll_frames` take the `Budget`, as they call the two of the list, and state nothing.
- **Leaves in other files** (`serialize_frame datagram_len add_sample_padding pad_first build_ack close_frame close_spaces`, `emit`) stay
  quiet. The fn that calls one reports beside the call.

## What a call asks, at most

| Call | Bytes |
|---|---|
| an ACK of `n` ranges after the first (`ack_ask`) | `2 (n + 2)` nodes of a record |
| a frame acknowledged or lost (`frame_ask`) | 6 index nodes and 3 range nodes: 312 |
| a record reported by the pump (`rec_ask`) | 16 `frame_ask`: 4,992 |
| room made for one record (`free_ask`) | a record's node and `rec_ask` |
| the frames of a 1-RTT packet, of another (`m_frames`) | 20,000, 5,100 |
| a frame of `n` bytes measured (`scratch`); placed too, `n` at most 58 (`place`) | `4 n + 8`; 592 |
| a close (`m_closing`) | 24,576 |
| a packet built (`m_packet`) | `m_frames` and 16,384 |
| a datagram, path datagram and room included (`poll_transmit_b`) | `m_c_transmit` = 147,456 |

## Caps raised

| Cap | Was | Is | Why |
|---|---|---|---|
| `m_c_transmit` | 0x8000 | 0x2_4000 | the payload serialized into a scratch buffer to learn its length, up to five times a packet; room made for three records |
| `m_c_write(n)` | 0x2000 + 4n | 0xA000 + 4n | a stream's first write makes its queue: up to `2 * STREAM_SEND_CAP` |
| `m_c_crypto_write(n)` | (`m_c_write`) | 0x2_4000 + 4n | the same, up to `2 * CRYPTO_SEND_CAP` |

`TURN_MEM` goes from 749 to 919 MiB (`lemma_turn_mem`); the plan allows 1 GiB. M7 and M3: `m_h3s_crypto_write` now stands on
`m_c_crypto_write`.

Cheapest way to win it back: `packet_len` and `datagram_len` make a `Vec` to count bytes. A fn that computes the length with
`varint_len` takes most of `m_c_transmit` away, and 1,348 of them are in a turn. It is a change of a body, so not this brief's.

## What the numbers rest on

- **The size in each `ask` is for review**, as mem-ask-sites says: Verus proves the sums, not that a step asks for that much.
- **A `Vec` grown by pushes doubles** (std's `RawVec`: 4 slots, 8 for bytes, then twice). `frame_push` (4 slots a push), `place`,
  `start` and `measure` in `quic::api_spec::mem_ask` count on it. No contract of vstd says so.
- **A quiet leaf** (above) is reported by its caller, and that number is for review.
- M0's `byteq::room` has landed; no place of M2's files uses it yet. Each that does takes a line out of textgate's list (`MAX_ASKS`).
- **ask-sites had a hole**: an `if .. else ..` in a clause was taken for the body, so `handshake_done_frame` was read as asking for nothing. Its
  caller did report it. The fix is phase-cl-m3's (RCA 2026-12-25-ask-sites-const there).
