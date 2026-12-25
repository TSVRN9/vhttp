# A bad random draw cost a slot its turn (cl-moves, 2026-12-25)

- **Defect**: fixed; in the server. A turn draws its randomness before it knows whom it serves. When the draw gives no fresh connection IDs, or the same one in both pools, the turn's work is not done
  (`fair::starved`, `pools_clash`). The rotation went on all the same: the slot whose timer was looked at, and the backlog step that was due, had had their turn. The slot waited a whole round, 102 turns, for the next one.
- **Effect**: with sound randomness, none that anyone would see: such a draw needs a collision of random connection IDs. The bound proved was `204 * (b + 1)` turns for `b` bad draws, so one bad draw cost up to 204 turns.
  A history whose bad draws fall on one slot's turn each time kept that slot's due timer waiting for ever, with one bad turn in 102.
- **Escape**: `waits::no_wait_over` was true and said so in its price. `master::moves` leaves out bad turns one by one. Nobody compared the two until the lift to the lives was planned (row `moves-lift`).
- **Class**: C35 A WAIT WITHOUT A BOUND: a turn that did nothing counted as the turn of the one it did nothing for.
- **Fix**: a turn that put its timer off for the draw leaves the slot counter where it was (`Turn.late`, `fair::turn_count`); a backlog step that starved keeps the backlog's turn (`fair::next_after`).
- **Catch**: `waits::no_wait_over` now has `204 + b` turns, ensured of every run. A rotation that goes on after a bad draw does not verify: `slot_at` counts the turns without `late`, and `run_at` ties the counter to it.
- **Evidence**: the old code cannot meet the new bound: put the bad draws on turns k, k + 102, k + 204, and so on. No run of the server was made to show it.
