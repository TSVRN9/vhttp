---
name: verus-proof-techniques
description: Use when a Verus fn is near or over the 8M rlimit, a proof passes on one Z3 seed but not others, a lemma shows quantifier/trigger blowup, or a big lemma needs splitting. Techniques that worked in this repo (mostly crates/ctasm, on branch phase-sc-ctasm), with pitfalls.
---

# Verus proof techniques (this repo)

## Never do
- Weaken or drop an `ensures` (a rule of the project). Splitting must leave every statement unchanged.
- Add `assume`, `admit`, `external_body`, `assume_specification`.
- Raise rlimit. It stays 4, and every fn stays under 8M on all 5 seeds.
- Trust one seed. A fn can pass seed 0 and fail seed 1 after an unrelated edit elsewhere in the crate (docs/rca/2026-11-16-smt-order-fragility.md, 2026-12-09-decode-pn-seed.md).

## Techniques
1. **Split a lemma by case or row.** When: one lemma proves several independent rows or instruction variants. Move: a named helper lemma per case, each with its own minimal `requires`, then a thin parent that calls them. Examples: `lemma_p_rem_at` was 9.28M; split into `lemma_p_rem_r1/r2/pi/pc` (crates/ctasm/src/gdom_eff.rs, commit c84f09c8), max 1.04M. Also `lemma_keep_exec` per instruction variant (523e1b38), `lemma_sext_byte_alu_mov` per width (75860f16, 10.1M to <0.8M), `lemma_edge_jcc` to `lemma_edge_jz` (92fbd8da, 7.94M to 4.4M). Pitfall: a split that keeps the same big `requires` buys little. Move the shared facts into the callee's own narrow `requires`.
2. **Name the pieces as open spec fns.** When: a big `let`-chain or `match` inside a spec fn is re-expanded in every proof. Move: lift each branch into `pub open spec fn rem_r1(..)`, `rem_r2(..)`, and have the original fn call them (gdom_prem.rs `p_rem`). Then the helper lemma's ensures mention `rem_r1(..)` and not the inlined body. Pitfall: the parent's assert about the combined shape (`p.pi == r1.0 + r2 + r4.0`) must stay as an explicit assert.
3. **Index-split forall.** When: the combined ensures is `forall|q| q < a.len()+b.len() ...`. Move: prove each part's forall in its own lemma, then in the parent `assert forall|q| ... by { if q < a.len() { .. } else { .. } }`. See `lemma_p_rem_pi` in gdom_eff.rs.
4. **`hide(ctx)` in the helper.** When: a big context predicate (`gctx`, `desc`, `agree`, `insn_at`, `ctx_of`) is in `requires` but the helper only needs to forward it. Move: `hide(gctx);` first line, then call the underlying lemma, which gets the facts back from its own `requires` (`lemma_p_rem_r2`). Pitfall first: many hides in one fn can be the cost. `shell::server::timer_step` took 6.5M with 15 hides and 0.2M with none (2026-12-22, seed 0), and `--profile-all` showed too few instantiations to explain it; so when a fn stays near 6M to 9M whatever you cut, delete every hide and measure again. Examples: a744bd03 (`ctx_of` hidden), 48c561c6 (`insn_at`). Pitfall: hiding a predicate that the body needs is a failure, not a speedup. 12a57a83 removed `hide(desc); hide(agree)` from `lemma_two_alu_mov_a` and 4885d0bd dropped `hide(alu_res)`, so measure each hide and delete the ones that do not help.
5. **Make the spec opaque.** When: a spec fn's body is a large forall or recursion that Z3 keeps unfolding. Move: `#[verifier::opaque]`, with `reveal` only in the lemmas that need the body (a744bd03 `term_map`; `nar_ok`, `refine_*`, `rel_ok`). Add a small `lemma_x_step`/`lemma_x_init` for loop invariants (decl_bind.rs `scanned`, `lemma_scanned_step`, commit 67386236). Pitfall: the first attempt e6a6d5ea was reverted (a374c2c8: `lemma_scanned_step` 8.26M); the retry added an explicit `assert forall ... by { if q == s {..} }` step proof. I did not confirm its final measurement.
6. **`#[verifier::spinoff_prover]`.** When: a fn is fine alone but drifts when the module or crate grows (shared-context cost, seed-dependent). Move: add the attribute so it runs in its own solver process (3ab237ea `lemma_agree_gpr_ctl`, 712e3fbe, `decode_pn`; `Server::part`, 89% of the cap in its module, 53% alone). Pitfall: a band-aid on an over-large lemma. `lemma_keep_exec` stayed 12M on 3 of 5 seeds under spinoff until it was split (technique 1). Split first.
7. **Minimal-`requires` sibling for the hot step.** When: an `ensures` needs few of the facts the parent carries. Move: a context lemma that establishes them once, plus a spun-off step lemma that takes only what it needs (3eaffd1d: `lemma_run2g_j` 8.77M into `lemma_run2g_ctx` + minimal `lemma_run2g_j`, all under 0.45M on 5 seeds). Also `lemma_root_seed/ent` taking `k` and the seed facts (48c561c6).
8. **State needed bounds in one assert before the arithmetic.** When: an overflow/arith check passes on some seeds only because the facts are implicit in lemma ensures (`decode_pn`, 2026-12-09-decode-pn-seed.md). Move: one `assert(a <= b && b <= MAX && c < w);` right before the op, plus spinoff_prover.
9. **Shrink what a caller sees.** When: a callee's body pulls a huge prelude (e.g. an unrelated vstd `extend_from_slice` spec reordering declarations). Move: keep call graphs of hot fns small, and do not rely on declaration order. The `smt_order_anchor` stop-gap only pinned one path (RCA 2026-11-16). Unverified here: trigger annotations (`#[trigger]` choices) as a fix, and `broadcast` group changes. I found no commit evidence for either.

10. **Cut an exec fn where its state has a name.** When: an exec fn of several calls is over the cap though each call is cheap: every callee's ensures is in scope for all that follows. Move: put each group of calls with its proof block in a fn whose ensures are what the rest reads, bundling facts only a later lemma reads into one opaque spec fn (`shell::server::sent_quiet`). `Server::turn` went from 11.7M to 3.0M when its two halves and their closing lemmas moved to `halves`; `second_half` from 9.2M to 2.0M with `work_rest` (seed 0, dev.sh). Four new plain ensures on `transmit_touched` had put its other caller, `Server::part`, over the cap; bundled it took 7.7M, and 5.2M with its closing lemmas in one (`lemma_sched_part`).
11. **Before you thread a missing fact through a spec, ask who reads it.** `wake::ready` asked for the connection's clock, which no TLS step's spec mentions. Its one reader was the AEAD limit's close, and one more clause on `Connection::close` made the clock unnecessary.
12. **A witness in an `exists` must be pinned to the run.** When: a statement says "some step did X" and proves without effort. Move: name the step's index in the run and read both its sides off `run[k]`, `run[k + 1]`; then ask of each field of those views what stops an invented one (the clock was free inside a turn: `units_frame`, `on_clock`, `flushed::spent_at`). Such a fact goes into `run_ok` through `step_ok`, and costs one `requires` per `lemma_unit_preserves_*`.

## Measure
- `scripts/quick.sh CRATE/MOD/FN` while proving; `scripts/rlimit-seeds.sh CRATE 5` for all five seeds of a crate; `scripts/prepush.sh CRATE..` before offering a merge.
- Under 5M on every seed is comfortable. 5M to 8M passes but will drift after the next merge, so split it. At or over 8M on any seed is a failure.
- Always measure the parent and every new helper. A split that moves cost into a helper only relocates it.
- Check the exit code, never the output tail.
- One quick.sh at a time in a tree: a second one overwrites the first's result file, and both then read as failed.

## Adding to this file
Found a move that worked and is not here, or a pitfall in one that is? Add it: when it applies, the move, one example with its fn, commit and
rlimit before and after. Say what you did not measure.
