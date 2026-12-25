# cl-mem0: the bytes a turn asks for (brief M0 of cl-mplan)

Rows: mem-turn-peak, mem-ask-sites. Base: `phase-cl-memturn` 2548fe34d. The caps are numbers only: **no exec fn ensures one yet**.

## The caps

| File | Caps |
|---|---|
| `h3::api_spec::mem_ask` | `m_h3_new m_h3_start m_h3_shutdown m_h3_small m_h3_data(n) m_h3_respond(n) m_h3_body(n)` |
| `tls::api_spec::mem_ask` | `m_tls_new(n) m_tls_on_crypto(n)` |
| `quic::api_spec::mem_ask` | `m_open(d)`, `m_c_*` for `ConnApi`, `m_h3s_*` for `H3ServerApi` |
| `quictls::api_spec::mem_ask` | `m_accept(d) m_receive(d) m_pump m_timeout m_transmit m_respond(n) m_body(n) m_cids m_goaway m_reset m_small`, `m_feed` |
| `shell::mem_ask` | `m_datagram(d) m_timer m_unit_pump m_unit_part m_unit_transmit(k) m_tail m_turn(d, k) TURN_MEM` |

| Cap | Bytes |
|---|---|
| `m_receive(d)` | 135,798,656 + 5,633 d (the datagram read twice) |
| `m_h3s_pump` | 88,235,904 (336 events of 180,224, 20 MiB for 1 MiB of data) |
| `m_pump` | 297,620,608 (the kept datagram at 65,535 bytes) |
| `m_timeout` | 96,903,040 |
| `m_transmit` | 49,152 a datagram |
| `TURN_MEM` | 964,294,779 = 919 MiB (`lemma_turn_mem`; 749 before cl-m2 raised `m_c_transmit`, `m_c_write` and the new `m_c_crypto_write`) |

It is above the plan's target of 256 MiB and within the 1 GiB it allows. 275 MiB are left for caps that turn out too low.
Two terms make most of it: the datagram read twice, and three pumps, each charged as if all 336 events ended a head and its trailers.

## The clause

A size of a type has no number in Verus, and a `global size_of` would be an axiom. So the caps are numbers under a predicate:

    sized() ==> final(b).asked() <= old(b).asked() + m_x(n)

`sized()` says `slot_bytes::<T>() <= N` for the types used, and **rustc checks each N by a `const` assertion in the same file**.
`lemma_sized` gives the numbers. A type that is missing goes into `sized`, `lemma_sized` and an assertion. A fn that asks for
nothing says `final(b).asked() <= old(b).asked()`, without `sized()`. A fn below an API may keep `n * slot_bytes::<T>()`.
The theorem at the top then has `sized()` as a hypothesis, to be named in docs/master-theorem.md.

A cap too low is raised by a message to M7, who keeps `TURN_MEM`.

## What the caps rest on

- Read off the code, with counts of an allocator that adds up what is asked (scratch only, on 2026-12-25):

| Call | Measured | Cap |
|---|---|---|
| a head and its trailers, worst of 14 shapes | 77,928 | 163,840 + 16 n |
| 40,000 bytes of unidirectional stream | 322,072 | 803,840 |
| `accept`, 1,200 bytes | 283,531 | over 100 MB (the constants of the whole call) |
| `transmit`, one datagram | 14,239 | 49,152 |
| 60,000 PING frames | 98 a byte | 5,633 a byte |
| 8,000 CRYPTO frames of one byte, apart | 392 a byte | the same |

- **No clause is quadratic.** `remove_hp` and `unprotect_kp` cut a long header's packet to its own end first, and a short header's
  packet is the datagram's last. `gather_b` asks for the merged runs and one slot more.
- **They need byteq's trees to keep their boxes, and they do now.** `split_b`, `join_b`, `pop_min_b`, `insert_b` and the rotations took a
  node out of its box and made a new box, for every node on the path. An ACK range is two bytes and does two splits, a pop and two joins
  on nodes of 104 bytes, so by its bound of 2,178 units a datagram of ranges could ask for about 7 GB. In `byteq::avl` an insert or a
  join now ensures `asked <= old + node_bytes::<V>()`, and a split, a pop, a lookup or a free ensures `asked <= old`. The table's
  measurements are from before.
