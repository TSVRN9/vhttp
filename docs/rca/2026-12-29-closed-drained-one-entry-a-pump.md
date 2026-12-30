# A Closed connection was freed one entry a pump, past the deadline `moves` allows (row closed-wake)

- **Defect**: a Closed connection keeps its slot until it is droppable, and each pump did one step of its teardown
  (`backlog_step`: one `free_some_b` node or one reaped stream, and h3 `drain_h3`: one tracked stream). Each step was
  bounded (rule 7), but nothing bounded how many steps there are against the time `master::moves` allows for `Wake`
  (`stall_turns()` = 1024 turns, a queued slot pumped within 204). From the proved capacities a Closed connection can
  need hundreds of thousands of pumps; measured, 64 streams took 66 (`docs/areas/cl-credit.md`). So the server could
  keep a dead connection's slot, and its `Wake` owed at every clock read past its end, far past the bound.
- **Escape**: rule 7 asks a bound per call, and every teardown proof was of one call. That a drop is reached at all
  (docs/rca/2026-12-11-closed-never-droppable.md, class C33) was proved since; that it is reached *soon* was not: the
  premise `lives_asleep_rest` took it without a proof.
- **Class**: C33, its second half: a teardown bounded per step, with no bound on the number of steps against the
  deadline that the statement puts on the whole.
- **Fix**: a Closed connection's teardown is freed whole in the tail of its first pump
  (`H3Api::drain_all`: every tracked stream, at most 108; `ConnApi::free_closed`: every teardown node and stream entry, at
  most `td_units_max()` steps, a constant cost; called from `QuicServerG::retire`), and the turn's drain counts the
  records. A pump of a Closed connection that keeps its slot therefore leaves it `swept_out`, and the next one drops it
  (`shell::dropped::pump_quick`).
- **Catch**: `shell::moves::lemma_shut` bounds the turns for which a Closed connection's `Wake` is owed
  (`MAX_CONNS + 1 + 2 * round()`, within `stall_turns()`) from `pump_quick`. A teardown that a pump does not finish
  fails `pump_quick` (`retired_left` or `!swept_out`), and so this bound.
- **Statement**: `master::moves` (`Wake`); `lives_asleep`'s premise `keeps` now takes a Closed queued slot's `Wake` as in
  hand, proved by `lemma_shut`.
- **Evidence**: the old server cannot prove `pump_quick`: one call left `td_pending` true. `docs/areas/cl-credit.md`
  has the measured 66 pumps.
