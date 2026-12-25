# cl-m6: the byte clauses of tls and quictls (brief M6 of cl-mplan)

Rows: mem-turn-peak, mem-crypto-table (open). Base: `phase-cl-mem0` 4846b0250. phase-srv-int is not merged yet: it and cl-mem0
have gone apart, and memturn is to land there first.

## tls: done

Every fn of tls that takes a `Budget` says how many bytes it asks for (47 fns). `TlsApi`:

| Fn | Clause |
|---|---|
| `new` | `asked <= + m_tls_new(n)` |
| `on_crypto` | `sized() ==> asked <= + m_tls_on_crypto(n)` |
| `drop_empty` | asks for nothing |

- **`m_tls_new` was too low**: 16,384 + 4 n, and is now 98,304 + 4 n. `new` makes the first ClientHello's kept fields (65,536) and two
  bitmaps of the extension types seen (8,192 each). `TURN_MEM` does not change.
- The parsers (`ch_parser`, `ext`) and the readers take no `Budget` and ask for nothing: they push into what `new` made.
- **The key schedule and the signature take no `Budget`**, because ct-check pins them. Their caller reports a constant of `tls::ask`.
  crates/tls/tests/ask.rs counts the bytes; nothing proves them (row mem-crypto-table).
- A flight asks for 271 KB at most, and `on_crypto`'s cap is 4 MiB. The cap can come down if `TURN_MEM` needs the room.

The cap is now 1 MiB + 4 n (`m_tls_on_crypto`), which pays for quictls's raises below.

## quictls: every clause stated

`QuicServerApi`'s caps are the `m_*` of `quictls::api_spec::mem_ask`; the getters, `next_request` and `drop_empty` ask for nothing.
Every fn below it says its bytes too: a constant (`A_INITIAL`, `MAX_DATAGRAM`), or the sum of what it calls.

- **Raised**: `m_feed` now adds up what it calls (the transport parameters' parser was missing); `m_transmit` 49,152 to
  57,344 (three packets protected, and the close past the AEAD's limits); `m_small` 16,384 to 32,768 (`retire` is two small calls).
  `TURN_MEM` goes from 785,512,571 to 789,882,907 = 753 MiB, under its 1 GiB.
- `sized()` is open: every fn here passes on clauses of quic and of tls.
- `initial_dcid` and `initial_keys_w` take no `Budget`. Their callers report `d` and 206 bytes, and crates/quictls/tests/ask.rs counts
  them (row mem-crypto-table). Every later key is derived on the stack and asks for nothing.
- `pump_crypto` was near its cap for a reason that was not bytes: choosing the level and feeding it in one body. `pump_next` now
  chooses, and `pump_crypto` costs half of what it did.

## quic: clauses stated here, proved elsewhere

- `H3ServerApi` and `H3sKpApi` have a byte clause on every method, as quictls is proved over them. **`H3ServerG` does not prove them
  yet**: that is brief M5's. Until its commits are merged, quic does not verify whole.
- `m_h3s_protect(k)` is new: 4,096 for each packet protected.
- `transmit` returns a datagram of at most 3 packets (proved), so `m_h3s_protect(3)` bounds it.
