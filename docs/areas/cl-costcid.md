# Area: cost (cl-costcid, with costtls)

End state: every entry point the shell calls has a proved O(d + log n) bound that no code can escape, nothing is
amortised, all memory is reserved up front, and `tools/cost_charge.py` is deleted.

Rows: `cat-C15-9b4`, `cat-C15-semantic-cost`, `cat-C5-insert`, `rca-smt-quic-pinned`, `tr-51`, `sc-budget-unticked`,
`sc-budget-roots`.

## What carries the claim

Two halves, both verified:

1. Verus: an entry point spends at most `x_*` units of the linear `Budget`, which only `tick` lowers. `shell::work::work_ok`
   carries it over a whole run, in the received bytes, the datagrams sent and the turns alone (master theorem, clause G).
2. `ctmir::cost_ctl`: over the MIR of the whole shipped program from `Server::turn`, every loop and every recursion passes a
   `tick`, so steps are at most `k1 * ticks + k0`. It reads the control graph only: no value, no type, so no construct is
   outside it. What it does not read is a line of a rows file: `const` (constant cost, by reading), `bulk` (one fill or
   copy of a length it ticks itself), `open` (not shown). The per-fn runs (`paid_loops`, `cost_rel` over the shipped dumps with its 1,438 pinned verdicts) read a subset of these bodies
   and are gone; `cost_rel` is run on its fixtures alone.

Buffers have no drop glue: they leave through a ticked `free`, `clear`, `pop` or `feed`, or `gone` when empty, and their
`Drop` calls `budget::unpaid`, which `cost_ctl` refuses. So a free nothing paid is refused too.

Wired into `scripts/ct-check.sh` on 2026-12-22 with `tools/ct-driver/cost-rows.txt`: nothing is refused, over the 4,145 bodies
that `Server::turn`, `part` and `stop` reach. The debt is the rows file's five `open` rows and the statement
`copy_nonoverlapping`: a copy or fill inside std whose length no tick is checked against (79 fns call one).

## Decisions

- **`Box` leaves the code, not enters the model.** The trees move onto slabs: nodes in a fixed-capacity `CapVec`, links
  as indices, a free list, all reserved when the connection is made. This gives reserved memory, a free that is one list
  push, and a drop with no recursion, and ctmir needs no heap. quinn's streams and quiche's packet lists reach the same
  place with slabs or rings; a boxed tree would need a trusted heap model and an allocation per insert.
- **Std helpers with an in-tree form are rewritten** rather than given a trusted row.
- **One unit** is one table entry read, compared or moved, or one byte copied.

- **A walk of a table of at most four entries is written out** (`Paths`, the recovery's slots): no loop, so nothing to
  pay and no interface to change.
- **Only shipped code carries a cost.** 219 budgeted fns had an older twin with a ghost cost. Where the shipped binary
  (`os::main`) cannot reach the twin, it is deleted and the budgeted fn takes its plain name; the few live fns that still
  called a twin now call the budgeted form.

## Order

1. Done: Q13, Q14 (the connection-ID tables); `poll_stream_events` and `stream_stop_sending`, whose tree work no tick paid.
2. Done: `byteq::avl::slab`, the AVL tree on reserved cells (its links are indices, its ownership ghost tokens).
3. Done: the ghost-cost twins deleted; tls, crypto, quictls, h3 and quic's buffers on the paid drop; quic's stream map on the
   slab; the turn's constants two orders lower (costmaster, finding MC-7).
   Every free paid (costmaster): `byteq::drops`, `CapVec::items`, `only`.
4. Done: `cost_ctl` refuses nothing; its rows file, its stage in ct-check with a control; `tools/cost_charge.py` deleted.
5. Next: the copies and fills of a length go through `bulk` fns of byteq that tick it, and the `open` rows go.
   Then `ring`'s pages and the boxed trees on reserved memory.
6. The sites the sweep still lists: Q17, Q18, `PendQ::find` and `bytes`, Q11, Q12, Q16, Q19, Q21-Q27, `datagram_len`; the
   ConnApi methods that take a Budget and drop it.

Not here: the close path is cl-closes', path eviction cl-evictwire's, the datagram decoders' cost and h3's output list
cl-outsdrop's, `vn_part` and the analyser's rows cl-costtls's. `phase-cl-costsem` is merged here.
