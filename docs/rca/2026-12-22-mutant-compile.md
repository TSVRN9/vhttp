# A mutant patch that applies but does not compile

- **Defect**: `T3b-M3`'s patch stopped compiling at 40d3b46 and `scripts/mutants.sh check` kept passing it until 9b2 Task 6 fix round 1
  rebuilt it: `check` ran only `git apply --check`. `run` had no verdict for it: Verus prints its result object and then a rustc error
  when only the compile fails, so a proof error block that matched the row's regex beside `error[E0425]` counted as a kill.
- **Escape**: a patch is source text that no compiler reads until a full `run`, which is the last step before a merge.
- **Class**: C6 (the registry vouches for a mutant that is none), C4.
- **Catch**: `check` (quick.sh, verify.sh) runs `cargo check` over every patch applied to the tree (`tools/mutants.py types`), in batches of
  patches whose hunks do not overlap; a failing batch is halved until the patch is named. `run` gives a mutant that does not compile the
  verdict `nocompile` (a rustc error code in the log, a VIR error, or no result object), never `pass`. A script, because the
  subject is whether rustc accepts a text.
- **Limits**: plain `cargo check` erases ghost code, so a stale name in a proof is found by `run` only. In a batch another patch could supply
  what a stale one lacks; `run` applies each alone.
- **Evidence**: gate-demos "mutants check: a patch that applies but does not compile", "mutants run: a patch that does not compile is no kill",
  "mutants verdict: a compile error beside a matching block".
