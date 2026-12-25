# cl-m6: the byte clauses of tls and quictls (brief M6 of cl-mplan)

Rows: mem-turn-peak, mem-crypto-table (open). Base: `phase-cl-mem0` 4846b0250. phase-srv-int is merged, and phase-cl-m3 with
the other briefs' work.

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

## quictls: every fn has a clause, and `QuicServerG::capped()` is real

`QuicServerApi`'s clauses are M7's, under `Self::capped()`. The glue now says `capped() = sized() && S::capped()`, where `S` is quic's
`H3ServerG`, whose calls M5 proved. The getters, `next_request` and `drop_empty` ask for nothing. Every fn below the trait says its
bytes too: a constant (`A_INITIAL`, `MAX_DATAGRAM`), or the sum of what it calls.

- **Caps**: `m_feed` now adds up what it calls (the transport parameters' parser was missing), and falls from 8,388,608 to 6,671,336 with
  `m_tls_on_crypto`. `m_transmit`'s own part goes from 16,384 to 24,576 (three packets sealed, and the close past the AEAD's limits), and
  `m_small` from 16,384 to 32,768 (`retire` is two small calls). `TURN_MEM` goes from 982,184,837 to 986,555,173 (937 to 941 MiB):
  the datagram's unit falls by 6.8 MB, and the 1,348 transmits of a turn add 11 MB. The merge commit 0785f95ef says 913 MiB, which is wrong.
- `sized()` is open: every fn here passes on clauses of quic and of tls.
- `initial_keys_w` takes no `Budget`. Its caller reports 206 bytes, and crates/quictls/tests/ask.rs counts them (row mem-crypto-table).
  Every later key is derived on the stack and asks for nothing.
- A datagram polled holds at most 3 packets (proved, up to `H3ServerApi::transmit`), so `m_seal(3, ..)` bounds its sealing.
- `pump_crypto` went over the rlimit with the clause, and no `hide` made it steady. `pump_next` now chooses the level and
  `pump_crypto` only feeds it, at half of its old cost.

## Count (2026-12-25, 05:40 UTC)

| Crate | Fns with a `Budget` | Clause proved | Left |
|---|---|---|---|
| tls | 50 (3 of them methods of `recorded.rs` under the trait's clauses) | 50 | 0 |
| quictls | 141 (21 of them the trait's methods in `api_impl.rs`) | 141 | 0 |

`has_path`, new with phase-srv-int, is the 141st: it asks for nothing.

Unfinished: `scripts/prepush.sh` never ran to its end on this branch (left to phase-cl-m45, which takes this head): shell's seeds 1 to 4 have
not run. At 24b20ce2b the tests, the 5 seeds of tls, quictls and quic, and shell's seed 0 ran and none failed; ct-check printed no failure, and its
exit was not read. Red: carryovers and rfc-quantity, both left to the merge. QSG-M10 is rewritten by hand for `pump_next`; whether it still fails as its
row says was not run.
