# Checks of the x86 walk that looked right and checked nothing (2026-12-27, cl-x86bg)

Nothing false was accepted: the proved checks decide, and each of these is around them.

- **Defects**:
  1. `crates/x86/tests/glue.rs` returns early and passes where `X86_STATIC` is not set, and `scripts/verify.sh` ran `image` and `stack` with it but not `glue`. Two of its tests had been wrong for the
     file since the allocator's stubs became calls (`-opt-disable=tailcallelim`), and every run was green.
  2. The survey counted a function as walked that the first table refuses, so `COLD=1` failed from 65b509c88 on and nobody saw it.
  3. `enters` in `tests/walks/join.rs` asked whether a joined call is accepted without the facts that `ef_walk::call_x` adds there (`ef_beneath`). About 40 functions were told that a call had been refused which had
     not, and got fewer rounds for it. This is the first defect of 2026-12-26-x86-search-and-check.md again, at another place.
- **Escape**: a test that is skipped is counted as one that passed; the cold run is in no gate; and the question of the search is a copy of the check's, which nothing compares with it.
- **Class**: a green result that does not say what was looked at.
- **Fix**: `verify.sh` runs `glue` on the static executable; the tests are those of the file that is built now; `enters` takes the facts from the same function as the walk, and what it finds takes back an earlier refusal.
- **Catch**: defect 1 by `verify.sh`. Defect 2 by `scripts/x86-cold.sh`, which demands the line that the test prints after the check. **Open**: `x86-cold.sh` is in `verify.sh` only from the landing on
  (docs/x86/landing.md), and nothing compares the search's question with the check's.
