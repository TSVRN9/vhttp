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
| `m_receive(d)` | 142,679,936 + 5,633 d (the datagram read twice) |
| `m_h3s_pump` | 91,774,848 (336 events of 180,224, 20 MiB for 1 MiB of data) |
| `m_pump` | 302,830,720 (the kept datagram at 65,535 bytes) |
| `m_timeout` | 100,441,984 |
| `m_transmit` | 163,840 a datagram |
| `TURN_MEM` | 964,294,779 = 919 MiB (`lemma_turn_mem`; 749 before cl-m2 raised `m_c_transmit`, `m_c_write` and the new `m_c_crypto_write`) |

It is above the plan's target of 256 MiB and within the 1 GiB it allows. 104 MiB are left for caps that turn out too low.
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
| `transmit`, one datagram | 14,239 | 163,840 |
| 60,000 PING frames | 98 a byte | 5,633 a byte |
| 8,000 CRYPTO frames of one byte, apart | 392 a byte; 113 since the trees keep their boxes | the same |

- **No clause is quadratic.** `remove_hp` and `unprotect_kp` cut a long header's packet to its own end first, and a short header's
  packet is the datagram's last. `gather_b` asks for the merged runs and one slot more.
- **They need byteq's trees to keep their boxes, and they do now.** `split_b`, `join_b`, `pop_min_b`, `insert_b` and the rotations took a
  node out of its box and made a new box, for every node on the path. An ACK range is two bytes and does two splits, a pop and two joins
  on nodes of 104 bytes, so by its bound of 2,178 units a datagram of ranges could ask for about 7 GB. In `byteq::avl` an insert or a
  join now ensures `asked <= old + node_bytes::<V>()`, and a split, a pop, a lookup or a free ensures `asked <= old`. The other
  measurements are from before.

## How to ask for memory (`byteq::room`, for M1 to M7)

| You want | Write | It ensures (exactly) |
|---|---|---|
| room for `n` entries | `vec_b::<T, _>(n, Tracked(bud))`, a `CapVec` | `asked + n * slot_bytes::<T>()`, `n + 1` units |
| a list that grows | `vec_b` at its largest length, then `CapVec::push` | the push asks for nothing, and requires room |
| a copy of `s` | `copy_b(s, Tracked(bud))`, a `Vec<u8>` | `asked + s.len()`, `2 * s.len() + 1` units |
| `x` in a box | `box_b(x, Tracked(bud))` | `asked + size_of::<T>()`, one unit |

There is no `push_b` on a bare `Vec`: vstd says nothing of a `Vec`'s capacity, so its proof would need a new premise on how std grows one.
Nothing shipped calls `room` yet; the briefs that prove a crate's clause do.

## The list of the other places

`crates/textgate` (`asks.rs`, verified) writes an `ask FILE TOKEN` line into tools/textgate-pins.txt for each place in a shipped crate's
src/, outside byteq, that asks the allocator some other way, and allows `MAX_ASKS` of them.

- **When you take places out**: lower `MAX_ASKS` to the new number in the same commit, and `scripts/textgate.sh --pins`.
- **When two branches meet**: take either side of the pins, run `--pins`, and set `MAX_ASKS` to `grep -c '^ask ' tools/textgate-pins.txt`.
  Above both sides' numbers less what each took out, the merge brought a new place: look at it.
- A line that is no allocation (ghost code, a push on a `CapVec` that shares its name with a bare `Vec` of the file) goes when the name does.
