# cl-m1: the bytes quic asks for to receive and parse (brief M1 of cl-mplan)

Row mem-turn-peak. Base: `phase-cl-mem0` 4846b0250, which `phase-srv-int` has passed (no fast-forward); cl-mplan has a brief start on the
head it names and merge the integration branch when that head lands.

## What is asked, and where it is proved

| Fn | Clause (`sized() ==>` unless it says no) |
|---|---|
| `payload::parse_payload` on n bytes | `m_payload(n)`: 88 a byte for the frame list, 88 * 32 more above 16 bytes, 8 a byte for the frames' own buffers |
| `header::parse_header`, `frame::parse_crypto`, `parse_stream`, `parse_new_connection_id`, `parse_close` | none: the caller reports, below |
| `protect::unprotect`, `protect_kp::unprotect_kp` | 240 a byte of the packet |
| `protect::open_datagram_b`, `protect_kp::open_datagram_kp_b` | `m_open(d)` = 16,384 + 256 d |
| `Frags` insert, `CryptoStream::on_crypto_c_b` | `m_frags(n)` = 22 n + 1,280 |
| `Reassembly::insert_b` | `m_ring(n, none)`: 2 n + 1,020, and 2,064 for a ring without slots; 0 for no byte |
| the seal: a packet of t bytes, a datagram of d in c packets | `m_seal_pkt(t)` = 1,264 + 4 t, `m_seal(c, d)` = 1,264 c + 4 d |
| `Connection::on_frame_b` | `m_c_load()` = 2,560 for each unit of `frame_load`: the frame, each of its bytes, each ACK range |
| `Connection::on_datagram_b` | `m_c_load() * plains_load(ps)`, 84, and the streams the datagram opens; so within `m_c_datagram` |
| `pipeline::receive_b`, `refeed_one_rtt_b` | `m_h3s_receive(d)`, the second and d for the header parsed once more |
| `pipeline::accept_datagram_b` | `m_open(d) + m_c_accept(0) + m_c_load() * d + 2 d + 84` |
| `pipeline::transmit_b` | `m_c_transmit() + 0x4000` |

**The streams a datagram opens are paid once.** `Connection::open_ask` is what the peer's unopened streams can still ask for. Each clause
from the frame to the datagram bounds `asked() + open_ask()`, so many frames cannot be charged for the same streams. From one
packet to all of them the clause is `Connection::asks_rx`, the same line under an opaque name: spelled out, its sum took
`on_counted_pkts_b` from 44% of the rlimit to 105%.

The frame list is the largest term. It is not quadratic: a payload is a part of its packet, and packets do not overlap. The constant of a packet
(32 slots of 88) is paid by its bytes, since a packet that is opened has 21 at least: 102 n + 2,816 <= 240 n.

## The caller asks for crypto

`pkt_ct`, `hp` and crypto keep their signatures (ct-check pins them), so `open_one` and `KeyPhase::open_1rtt` ask from the table `m_open_ct` (4 n) and
`m_open_sel` (5 n), and the seals from `m_seal_ct` (4 n). Nothing proves the table: row mem-crypto-sizes.

The parsers of a header and of one frame take no `Budget` either. They tick nothing, and ct-check calls a fn that takes the `Budget` and does
unticked work unpaid; their pinned steps also moved. Their callers report `header_used` and `taken`, the bytes of the input that the copies are
of. That a parser copies no more than that is read off its code: the same row.

## Count (2026-12-25)

**128 fns done, 0 left**, of the exec fns in M1's files that take a `Budget` (138 before the parsers gave theirs back).

Over 80 fns of these files may allocate and take none (a list from `tools/ask_sites.py`'s own call graph). Those on a shipped path are called,
through each other, by a fn that has a clause and reports for them; `scripts/ask-sites.sh` fails when it does not. The others are the
twins from before the budget (`Frags::insert`, `CryptoStream::on_crypto`, `Reassembly::insert`, `protect::protect`, ..), whose callers are
each other, tests, or `transmit_b`, which reports for `protect_datagram`.

## For the other briefs

- `m_c_datagram` holds 8 MiB for records acknowledged (`m_c_records`). The proof does not need them: `ack_ask` is within the load.

## At the handover

Four fns of quic are over 7,000,000 on some seed at the head checked (none over 8,000,000): `on_frame_b` 7,703,940, `H3ServerG::goaway`
7,371,438, `pseudo_packet` 7,053,597, `store_crypto_b` 7,020,358. phase-cl-m3's d66e1ee5b cuts these four and is not merged here.
