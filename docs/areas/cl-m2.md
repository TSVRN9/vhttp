# cl-m2: the bytes that quic's send path and recovery ask for (brief M2 of cl-mplan)

Rows: mem-turn-peak, mem-ask-sites. Base: `phase-cl-mem0`, with `phase-cl-m3` merged in.

## Count (2026-12-25)

**192 fns of 192 done, none left**: every fn of M2's files that takes a `Budget` states what it asks. 20 of them are
`recovery/api_impl.rs`, whose clauses stand on the `RecoveryApi` trait. By file: conn/tx_* 35, conn/rec_* 17, streams/poll 14,
streams/send 6, send_stream 21, sent_store 11, codec_c 18, rec_frames 1, recovery/ 69. On the way, in files of other briefs:
the acked and lost fns of conn/cids, streams/acked, `LocalCids::pending_frame`, `put_varint_c` of h3.

Not in the count: the `ConnApi` clauses (`poll_transmit`, `stream_write`, `crypto_write`, ..), which are M3's. `poll_transmit_b`
ensures `m_c_transmit()`, ready for the first.

## What a call asks, at most

| Call | Bytes |
|---|---|
| an ACK of `n` ranges after the first (`ack_ask`) | `2 (n + 2)` nodes of a record |
| a frame acknowledged or lost (`frame_ask`) | 6 index nodes and 3 range nodes: 312 |
| a record reported by the pump (`rec_ask`) | 16 `frame_ask`: 4,992 |
| room made for one record (`free_ask`) | a record's node and `rec_ask` |
| the frames of a 1-RTT packet, of another (`m_frames`) | 20,000, 5,100 |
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
- The quiet fns (`ping_start`, `make_packet`, `poll_closing_b`, ..) take no `Budget`. Their caller reports for them.
- M0's constructors (`vec_b`, `push_b`, ..) had not landed. When they do, the `ask`s beside a buffer go.
