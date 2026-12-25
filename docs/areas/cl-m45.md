# cl-m45: the bytes that h3 and quic's h3s_* ask for (briefs M4 and M5 of cl-mplan)

Rows: mem-turn-peak, mem-ask-sites. Base: `phase-cl-mem0`, with `phase-cl-m3` (and through it M1, M2, M6, M7) merged in. The brief named
`phase-srv-int` as the base; `phase-cl-mem0` was no fast-forward of it.

## Count (2026-12-25)

**399 fns of 399 done, none left.** h3: 240 fns that take a `Budget`. quic: 159 in h3s_*.rs and h3_server_api.rs, two of them `has_path`, which
`phase-srv-int` brought on 2026-12-25 (so did `quictls`, two, and the shell's `record`; each asks for nothing, by ensures). A fn counts when its own
`ensures` names `asked()`, or when it is a trait's method whose clause stands on the trait (`H3Api`, `H3ServerApi`, `H3sKpApi`). The old
`owed` clauses stay.

## The clauses

- **h3, what the server runs** (`H3Conn`, `req_stream`, `uni_tok`, `section_dec`): `asked + old(self).bytes() <= old(asked) + final(self).bytes()`
  for a machine that grows by what it is fed, and the caps `m_h3_*` on `H3Api`. No cap of M0's for h3 was too low.
- **h3, the older machines** (`request`, `uni`, the whole-section decoder, `validate_request_b`), which `H3Conn` does not call: 4001 a byte of
  request stream, 16 a byte of a unidirectional one, 124 a byte of a field section. Bounds, not caps: no `m_*` names them.
- **quic, h3s_\*: under `C::capped()`** (the caps `m_c_*` of the `ConnApi` inside). `Connection::capped()` is `sized()`, so for the shipped type
  they hold under `sized()` alone. A new `ConnApi` must state `capped()`, and proves its caps or says `false`.
- `H3ServerApi::capped()` is what `quictls`'s `QuicServerG` needs to state its own (docs/areas/cl-m7.md).

## Caps raised

| Cap | Was | Is | Why |
|---|---|---|---|
| `m_h3s_event` | 7 `m_c_small` and 0x800 for the outputs | 6 `m_c_close(0)` and one `m_c_small` | an output can close the connection; that only one of a pump's does is not proved |
| `m_h3s_accept(d)` | no processing | `m_c_datagram(d) + d` more | `accept_conn` processes the first datagram; its header's IDs are copied |
| `m_h3s_receive(d)` | `m_open + m_c_datagram` | `d + m_c_small()` more | a refeed reads the header first; the reset tail goes to `on_reset_candidate` |

`accept` is now the dearest call of a datagram (`lemma_m_accept_most`, in place of `lemma_m_receive_most`), and `UnitsG::open_conn` says so. `TURN_MEM` is 986,555,173
(941 MiB) with the raises of M2, M3 and M6. 83 MiB are left under the 1 GiB of the plan.

Cheapest way to win some back: a proof that at most one output of a pump closes takes 336 * 5 * 0x2000 (13 MiB) off each of a turn's three pumps.

## What the numbers rest on

- The size in each `ask` is for review (mem-ask-sites).
- `HELD_BOX` (512) for the `Box<SecRequest>` of a held head, and the two sizes added to `sized()` (`PEntry` 48, the held map's node 40), are
  checked by rustc in `mem_ask.rs`.

## Hand-over (2026-12-25)

This branch now holds all of the memory work: phase-cl-mem0, m1, m2, m3, m6 and m7 at their last heads, and phase-srv-int d50a0bc1d with cl-memturn
as landed. Where several had split the same fn for the rlimit, one split stands: the landed one of `on_gated_one_b`, `commit_record_b`,
`on_counted_pkts_b`, `add_spaces_b` and `lemma_unit_preserves_tail`; this branch's of the shell's `reset`. Five seeds of byteq, textgate, tls, h3,
quictls, shell and quic at ae3442f41: nothing above 7,000,000 (the highest is `tls_step`, 6.91M). ct-check and all tests pass there.
