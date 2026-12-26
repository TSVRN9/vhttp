# The search of the x86 walk and its check disagreed, and nobody was told (2026-12-26, cl-x86bg)

Nothing false was accepted in any of these: what the search proposes is not trusted, and a wrong proposal is refused. Each cost days, as the walk only said "refused".

- **Defects**:
  1. `tests/walks/join.rs` asked whether a call is accepted with the facts and the file at 0; `ef_walk::enter_x` asked without. Every round proposed the same call again until the search gave up ("joins without end").
  2. After the call was joined with another, the search asked about the call as it was before.
  3. The count of argument registers in the producer of entries was not carried on (`r += 1` lost in an edit, `96f6822fb`): every argument after the first stood in the first one's register.
  4. `ret_x` was proved and called from nowhere, so no function that returns after a loop walked.
  5. `static-build.sh` built with the crates that an older driver had compiled: the dump was not that of the file.
- **Escape**: no gate looks at how much is accepted, so a change that loses functions, or a proved step that nobody takes, changes no result. The survey is run by hand.
- **Class**: a search and its check written twice. For what the check accepts there is no danger; for what it refuses there is no report.
- **Fix**: `enter_x` asks with the file at 0, as returns and routine calls do; the search asks about the joined call; `static-build.sh` builds every crate again where the driver is newer than the file.
- **Catch**: the first table of `rt_start`'s row is a test that must be accepted, and must be refused with a call left out or a fact too many (`COLD` in `tests/walk.rs`). **Open**: a floor on the number of functions that walk (docs/x86/tasks.md).
