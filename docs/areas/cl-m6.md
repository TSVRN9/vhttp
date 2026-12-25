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
