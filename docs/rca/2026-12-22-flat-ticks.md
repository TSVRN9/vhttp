# Steps charged in one sum, away from where they are made (2026-12-22)

- **Defect**: a budgeted fn ticked one amount before a loop, or before a call into a loop that took no Budget, and the loop's
  rounds ticked nothing. The bound "ticks <= x" then holds of the amount the author wrote down, whatever the loop does:
  `EvictedCids::is_gone` paid one tick for a scan of the evicted CIDs (fixed in batch 14, 9a13b005), `EvictedCids::prune`
  and `TlsTp::find` still did it, and `authority_covered` paid 0x4000 and called `Names::covers` without the Budget.
- **Escape**: Verus proves the ticks against the bound, and `decreases` proves that the loop ends; nothing in either says that a
  round has a tick. That is `cost_rel_mir`'s half (MIR steps at most `k1 * ticks + k0`), and it answers `none .. Unresolved`
  or `Unsupported` for most budgeted fns (a std body, a `Box`). A fn listed so was pinned, reviewed for its verdict, and its
  ticks were read by nobody: the refusal of an unpaid loop and the refusal of an unknown construct had one line between them.
- **Class**: cost claims that are promises. The variant: the check that would refuse is precise, so it gives up on the whole
  body for a construct that has nothing to do with the loops.
- **Fix**: every loop of a budgeted fn ticks on each round, and a callee that loops takes the Budget, contracts unchanged.
  tls's key schedule returns its work as a ghost count, asserted against the tick, as the other crypto entries did.
- **Peers**: quiche, quinn and ngtcp2 have no such claim to compare with.
- **Catch**: `ctmir::paid_loops`, proved: `pipeline` accepts a dump only if `steps_paid` holds of it. For every fn that takes
  the Budget, of any crate and whatever its `cost_rel_mir` verdict:
  - every cycle of its control flow passes a call that ticks on each of its returns;
  - every callee is the standard library's, takes the Budget, can only make a fixed number of steps (no cycle, and only such
    callees), or has a `counted` line (`tools/ct-driver/counted-budget.txt`, with its reason);
  - every recursion of budgeted fns has a member that ticks on each of its returns.

  It reads only the control flow and the calls, so no construct makes it give up. A callee without a body is refused, so
  h3, quic, quictls and shell are now encoded (`.cargo/shipped.toml`) and the binary's dump holds every body.
- **Evidence**: `tools/ct-fixtures/rel/ct_rel_flat`: seven `flat_*` fns whose contracts hold in Verus and which must be refused,
  by name (`expected-flat.txt`), beside the `paid_*` ones, which must not. Its first run over the shipped dumps named the
  known sites and the rest of the sweep's list.

## What it does not say

- How much a tick pays: a round may tick 1 and copy a page. `cost_rel_mir` bounds that where it reaches.
- A library fn's steps (`Vec::extend_from_slice`, `clone`) are its caller's to tick.
- Drops: a `Drop` is not followed, so a value whose drop loops (a tree's nodes, a list of buffers) is charged by hand.
  Unwinding is not followed either: nothing in the server unwinds.

The three are carryover sc-budget-drops.
