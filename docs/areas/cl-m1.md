# cl-m1: the bytes quic asks for to receive and parse (brief M1 of cl-mplan)

Row mem-turn-peak. Base: `phase-cl-mem0` 4846b0250, which `phase-srv-int` has passed (no fast-forward); cl-mplan has a brief start on the
head it names and merge the integration branch when that head lands.

## What is asked, and where it is proved

| Fn | Clause (`sized() ==>` unless it says no) |
|---|---|
| `payload::parse_payload` on n bytes | `m_payload(n)`: 88 a byte for the frame list, 88 * 32 more above 16 bytes, 8 a byte for the frames' own buffers |
| `header::parse_header` | the bytes the header and its packet take, no hypothesis |
| `protect::unprotect`, `protect_kp::unprotect_kp` | 240 a byte of the packet |
| `protect::open_datagram_b`, `protect_kp::open_datagram_kp_b` | `m_open(d)` = 16,384 + 256 d |

The frame list is the largest term. It is not quadratic: a payload is a part of its packet, and packets do not overlap. The constant of a packet
(32 slots of 88) is paid by its bytes, since a packet that is opened has 21 at least: 102 n + 2,816 <= 240 n.

## The caller asks for crypto

`pkt_ct`, `hp` and crypto keep their signatures (ct-check pins them), so `open_one` and `KeyPhase::open_1rtt` ask from the table `m_open_ct` (4 n) and
`m_open_sel` (5 n). Nothing proves the table: row mem-crypto-sizes.
