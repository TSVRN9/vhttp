# cl-m7: what a turn asks the allocator for (brief M7 of cl-mplan)

Row: mem-turn-peak. Base: `phase-cl-mem0` 4846b0250, then `phase-srv-int`.

## What is proved

`Server::boot`, `turn`, `part` and `stop` ensure, for every turn so far:

    U::capped() ==> peak_ok(r.hist(), r.res().asked)

- `Res.asked` has one entry a clock read, beside `steps`. It is `Budget::asked()` of the turn's one budget at its end.
- `master::peak_ok(h, asked)`: there is an entry for each turn. Each is at most `m_turn(bytes received, datagrams sent)` and at most `TURN_MEM`.
- `peak::theorem_peak_shipped`: from `peak_ok` and `mem_bounded` of what was held when the turn began, the bytes held at any moment
  of it are at most `MEM_TOTAL + TURN_MEM` = 2,398,425,989 (2.23 GiB).
- So `turn` ensures, under the same premise, `s.mem_len() + r.res().asked.last() <= MEM_TOTAL + TURN_MEM`.
- `critic::peak` refuses a turn over `m_turn`, a turn over `TURN_MEM` and a turn with no entry, and shows a history that meets those premises.

## What is not proved: `capped()` is false

`UnitsG::capped()` is `mem_ask::calls_capped`: `S::capped() && R::capped() && RetryKey::capped() && sized()`. Of the three calls below the shell
`RouteTable` and `RetryKey` say `sized()` since cl-m3; `QuicServerG` says `capped() = false`, so **nothing is claimed of the shipped server yet**, and `peak_ok` is no conjunct of `master`.

| Set to `sized()` | In | When its methods prove their clauses in |
|---|---|---|
| `QuicServerG::capped` | crates/quictls/src/qsg/api_impl.rs | quictls/src/api.rs (`QuicServerApi`) |
| `RouteTable::capped` (done, cl-m3) | crates/quic/src/route/table.rs | quic/src/api/route.rs (`RouteApi`) |
| `RetryKey::capped` (done, cl-m3) | crates/quic/src/admission.rs | quic/src/api/p10a.rs (`AdmissionApi`) |

The clauses are on the traits already, as `Self::capped() ==> final(b).asked() <= old(b).asked() + m_x`. A brief that has the same clause
without `capped()` keeps its own on a conflict; the shell's proofs hold with it. When all three say `sized()`:

1. nothing in the shell's proofs changes;
2. `peak_ok` goes into `master` under `sized()`, and `sized()` is named as a hypothesis in docs/master-theorem.md;
3. row mem-turn-peak closes for turns. Boot stays open.

`route::lookup` asks for nothing unless it answers with a Version Negotiation packet, so a draw's 24 lookups are free. The caps new here are
`m_route_op`, `m_vn`, `m_decide`, `m_retry` (quic) and `m_handler`, `m_answer`, `m_tail_calls` (shell). `TURN_MEM` is as cl-mem0 left it.

## Outside the count

- `Io::send`, `recv` and `random` take no `Budget`: what the adapter allocates in them is not counted.
- Boot has mints of its own (`BOOT_MEM` of the row).
- The size a report gives is for review; `scripts/ask-sites.sh` checks only that there is one.

## Changed in exec code

`handler::reply` makes its one header line with its room (`Vec::with_capacity(1)`): the first push into an empty list asked for more than a line.
Two method calls are written as paths (`CapVec::pop`, `QuicServerApi::on_reset_candidate`), so that ask-sites can tell what they call.
