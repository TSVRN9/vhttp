# Area: cost (cl-costcid, with costtls)

End state: every entry point the shell calls has a proved O(d + log n) bound that no code can escape, nothing is
amortised, all memory is reserved up front, and `tools/cost_charge.py` is deleted.

Rows: `cat-C15-9b4`, `cat-C15-semantic-cost`, `cat-C5-insert`, `rca-smt-quic-pinned`, `tr-51`, `sc-budget-unticked`,
`sc-budget-roots`.

## What carries the claim

Two halves, both verified:

1. Verus: an entry point spends at most `x_*` units of the linear `Budget`, which only `tick` lowers.
2. ctmir's `cost_rel_mir`: a budgeted fn's MIR steps are at most `k1 * ticks + k0`. A cycle with no tick in it, or a callee
   whose work nothing pays, is `UnpaidCycle`, not a bound. `budget_cover` refuses a dump with a budgeted fn that is no
   root, so new code cannot stay outside.

So "nothing escapes" is exactly: every line of `tools/ct-driver/expected-budget.txt` reads `cost-rel`. No new check is
needed, and a script (`cost_charge.py`) adds nothing once that holds. Of 816 lines, 86 are `cost-rel`, 3 `Unpaid` and
727 are bodies ctmir does not cover. The report names only the first reason of each (2026-12-22):

| first reason | fns | side |
|---|---|---|
| a local type outside the subset | about 230 | quic: to be confirmed type by type; `Box` (the AVL trees, `ring`'s pages) is the known one |
| a generic std fn at args the model does not admit (`Vec` ops of `CapVec`, `SmallQ`) | 61 | costtls (model) |
| `Option::is_some`, `is_none`, `Result::is_ok` | 40 | here: `matches!`, no model row |
| `Option::unwrap`, `vstd::unreached`, any diverging call | 16 and `SmallQ` | costtls (a diverging call ends the run) |
| `Vec`'s `Index`, `set`, `Deref`, `Drop` at other element types | 57 | costtls |
| `mem::swap`, `<[T; N]>::as_slice` at other N | 19 | costtls |
| h3 fns called from quic, whose MIR the shipped build does not encode | 19 | here: h3 joins the encoded crates |
| tuple constants, constants of ghost types, nesting depth | 18 | costtls |

## Decisions

- **`Box` leaves the code, not enters the model.** The trees move onto slabs: nodes in a fixed-capacity `CapVec`, links
  as indices, a free list, all reserved when the connection is made. This gives reserved memory, a free that is one list
  push, and a drop with no recursion, and ctmir needs no heap. quinn's streams and quiche's packet lists reach the same
  place with slabs or rings; a boxed tree would need a trusted heap model and an allocation per insert.
- **Std helpers with an in-tree form are rewritten** rather than given a trusted row.
- **One unit** is one table entry read, compared or moved, or one byte copied.

- **Only shipped code carries a cost.** 219 budgeted fns had an older twin with a ghost cost. Where the shipped binary
  (`os::main`) cannot reach the twin, it is deleted and the budgeted fn takes its plain name; the few live fns that still
  called a twin now call the budgeted form.

## Order

1. Done: Q13, Q14 (the connection-ID tables); `poll_stream_events` and `stream_stop_sending`, whose tree work no tick paid.
2. Done: `byteq::avl::slab`, the AVL tree on reserved cells (its links are indices, its ownership ghost tokens).
3. Under way: the streams' ghost-cost twins deleted; then the slab's users one at a time: quic's stream map, h3's tables,
   sent records, frags, ranges, the route table.
4. `ring`'s pages on a reserved pool.
5. h3's MIR encoded; `is_some`, `is_none`, `is_ok` rewritten. Measure again.
6. The sites the sweep still lists: Q17, Q18, `count_challenges`, `PendQ::find` and `bytes`, Q11, Q12, Q16, Q19, Q21-Q27;
   `datagram_len`'s walk of the frames; the ConnApi methods that take a Budget and drop it (`next_timeout`,
   `on_peer_params`, `on_tls_alert`, `on_reset_candidate`, `drop_empty`, `poll_cid_updates`).
7. With every line `cost-rel`: delete `tools/cost_charge.py`, `scripts/cost-charge.sh` and their TRUSTED.md row.

Not here: the close path is cl-closes', path eviction cl-evictwire's, the datagram decoders' cost and h3's output list
cl-outsdrop's, `vn_part` and the analyser's rows cl-costtls's. `phase-cl-costsem` is merged here.
