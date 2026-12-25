# cl-m3: the bytes that the rest of quic asks for (brief M3 of cl-mplan)

Rows: mem-turn-peak, mem-ask-sites, mem-with-cap. Base: `phase-srv-int`, with phase-cl-m1, m2, m6, m7 and m45 merged in (their heads of 2026-12-25; m2 up to 6a9dd78f9).

## Count (2026-12-25)

**256 fns of 258 done**: every fn of M3's files that takes a `Budget` states what it asks. The two left are the exec witnesses
`api::conn::sat_ConnApi_open` and `api_spec::evict::sat_conn_evicts`: no exec fn calls them, so no bound rests on them.
Not in the count: 58 trait impls, whose clauses stand on the traits, `ConnApi` among them.

`Connection::capped()`, `RouteTable::capped()` and `RetryKey::capped()` say `sized()`, so the clauses of `ConnApi`, `RouteApi` and `AdmissionApi`
hold of the shipped types under the hypothesis `sized()` alone. `QuicServerG::capped()` is
`sized() && S::capped()` since cl-m6, so the caps of the whole server hold under `sized()`. Start-up is what mem-turn-peak has left.

## Caps changed

| Cap | Was | Is | Why |
|---|---|---|---|
| `m_c_events` | 0x1_0000 | 0x1_A000 | three lists of at most `EV_CAP` = 336 events of 40 bytes, and six index nodes of 32 for each event |
| `m_route_remove` | (`m_route_op`) | 0x2_8000 | three nodes for each of 816 tokens, four for each of 17 IDs; a tail is 34 operations and one removal |
| `m_c_timeout` | 0x84_0000 | 0x800 | six nodes of records marked lost, an ACK's list, two connection IDs |
| `m_c_backlog` | 0x10_0000 | 0x4000 | one step: `B_PUMP` = 4,096 bytes delivered, one record's 16 frames, index nodes |

`TURN_MEM` = 986,555,173 (941 MiB, under the 1 GiB of the plan); MEM_TOTAL + TURN_MEM = 2,402,796,325.

## Where it is proved

- `conn/asks.rs`: `lemma_conn_asks`, `lemma_events_ask`, `lemma_cids_ask` put the sums of the `_b` twins under the caps; `conn/api_impl.rs` calls them.
- `conn/mem.rs`: `m_pns`, `m_events` and the other terms of a connection's own lists. `ask.rs`: `m_cid`, `m_new_path`.

## What the numbers rest on

- **The size in each `ask` is for review** (mem-ask-sites): Verus proves the sums, not that a step asks for that much.
- **A push on a `Vec` made with its room** (`Connection.events`, `Connection.cid_updates`) is not reported: it asks for nothing while the length stays under
  the capacity. The bound on the length is proved; that std keeps the capacity is row mem-with-cap.
- The quiet fns take no `Budget`; the caller reports for each step in the block it stands in.
- **The parsers of a header and of one frame are quiet** (`header.rs`; `bytes_at` to `parse_close` in `frame.rs`; `version_negotiation`, `vn_packet`;
  `initial_parts`). They return their cost and tick nothing, so with a `Budget` ct-check calls them unpaid (12, and the cap is 3). Their callers, which
  tick that cost, report the bytes: `header_used` of the header, `taken` of the frame, `m_vn` of an answer. The callers' clauses are the same as before.

## Changed in exec code

The original DCID read from a Retry token is copied with `exact_copy` in place of `with_capacity` and `put_slice`: the same bytes, a buffer of
the exact length. The rest is ghost: `Tracked<&mut Budget>` parameters and `ask`s, and allocations moved from a struct literal into `let`s before it.

Also: `poll_transmit_body_b`'s closing arm stands in `poll_run`, its only caller; `on_frame_b`'s three equal arms are one; `goaway`, `pseudo_packet` and
`store_crypto_b` call a small fn each (`joined`, `put_mac_input`, `crx_put_b`). The same calls in the same order, cut for the rlimit.

## Left near the cap

`shell::units_g::state::UnitsG::pump_unit` takes 7,434,237 to 7,469,346 on five seeds, over the 7,000,000 a handover aims at and under the cap of 8,000,000.
More than half of it is the call of `finish` and what follows. Replacing `lemma_wf` by the bounds it is called for made it dearer (99% in dev.sh, from 78%).
A split before `finish` returns the slot by value from one more fn, one more copy of its keys, so it was not made.
