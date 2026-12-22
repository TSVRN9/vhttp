# mutants.sh: a focused run's `--verify-only-module` reached the extra `-p` packages (2026-12-15)

- **Defect**: `scripts/mutants.sh`'s `one()` runs `cargo verus focus $vf -- --verify-only-module M ...` in the mutant's
  crate. Since F-E9R, `scripts/verus-features.sh` adds `-p` for a table crate reached only through other crates
  (`-p loader -p byteq --features root` for loader). Cargo then compiles byteq under the same Verus arguments, and
  `--verify-only-module load` fails there ("could not find module load"). The mutant's JSON then has no results, so
  the row reads as not killed.
- **Effect**: a false "not killed" for loader's SCM-chain, SCM-key and SCM-load on the A10c merge into phase-sc-ctasm.
  It fails closed: a missing result is never read as a kill (tools/mutants.py), so no false kill was possible.
- **Escape**: `one()` cleans only the mutant's crate, so byteq is skipped whenever it is already fresh in the worktree's
  target. Whether the error appears depends on which rows ran first in that worktree. The full run on main
  (2026-12-14) happened to verify byteq first and killed all three.
- **Class**: C-harness, a run's arguments applied to more packages than the run means them for, hidden by build
  caching.
- **Fix and catch**: `one()` first verifies each extra `-p` package whole, under its own features from
  verus-features.sh, so the focused run finds it fresh. The order no longer matters. If that whole run fails, the row
  is not killed and its log says why (fail closed). `verus-features.sh --check` still sees every `cargo verus focus`
  line pass `$vf`.
