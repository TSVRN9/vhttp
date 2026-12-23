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
6. **`#[verifier::spinoff_prover]`.** When: a fn is fine alone but drifts when the module or crate grows (shared-context cost, seed-dependent). Move: add the attribute so it runs in its own solver process (3ab237ea `lemma_agree_gpr_ctl`, 712e3fbe, `decode_pn`). Pitfall: a band-aid on an over-large lemma. `lemma_keep_exec` stayed 12M on 3 of 5 seeds under spinoff until it was split (technique 1). Split first. Two more (2026-12-22, `quic::protect`, seed 0): an edit to one fn moved its neighbours (`lemma_protected_long` and three more went past the limit when `scan` changed), and giving each its own process brought all under 55%. And a spun-off fn must not `hide(f)` an `f` it does not otherwise reach: a whole-crate run then stops with `use of undeclared variable fuel%..f` (`lemma_protected_open`), while `dev.sh` on the module passes.
7. **Minimal-`requires` sibling for the hot step.** When: an `ensures` needs few of the facts the parent carries. Move: a context lemma that establishes them once, plus a spun-off step lemma that takes only what it needs (3eaffd1d: `lemma_run2g_j` 8.77M into `lemma_run2g_ctx` + minimal `lemma_run2g_j`, all under 0.45M on 5 seeds). Also `lemma_root_seed/ent` taking `k` and the seed facts (48c561c6).
8. **State needed bounds in one assert before the arithmetic.** When: an overflow/arith check passes on some seeds only because the facts are implicit in lemma ensures (`decode_pn`, 2026-12-09-decode-pn-seed.md). Move: one `assert(a <= b && b <= MAX && c < w);` right before the op, plus spinoff_prover.
9. **Shrink what a caller sees.** When: a callee's body pulls a huge prelude (e.g. an unrelated vstd `extend_from_slice` spec reordering declarations). Move: keep call graphs of hot fns small, and do not rely on declaration order. The `smt_order_anchor` stop-gap only pinned one path (RCA 2026-11-16). Unverified here: trigger annotations (`#[trigger]` choices) as a fix, and `broadcast` group changes. I found no commit evidence for either.

10. **Hide the specs a dispatcher only passes on.** When: a fn that matches on a kind and calls one proved fn an arm is near the cap. Move: `hide(..)` each
   big spec its callees' ensures name (the signature specs, the work constants), first lines of the body. `tls::sign::sign_cv` 9,553,334 to 1.9M with five hides.
11. **State the distributive step.** When: `(a + b) * h` in a definition meets `a * h` and `b * h` from two callees. It may prove by luck and stop when a dependency gains
   lemmas. Move: `assert(c() == a * h + b * h) by (nonlinear_arith) requires c() == (a + b) * h;` (quic `em_ins_raw`, `em_remove_root_b`).
12. **A potential for a second count.** To bound X by the units spent without touching the unit clauses: `owed(b, z) = x + z * units left`, ensured never to rise.
   It chains over calls and loops as a plain comparison (byteq `budget.rs`, `lemma_owed_up`). A generic callee says it for every `z` from its own size up; one that names a
   caller's `z` cannot be used by a caller with a larger one.
13. **`&mut` and hidden `wf`.** An ensures names the new value with `final(x)`; a loop in a fn that hides `wf` needs each fact it uses of `wf` as an invariant of its own.
14. **Constant loops.** A loop over a buffer of fixed size with `if i < n` inside, in place of one up to `n`, gives the MIR cost check a constant and needs no tick
   (crypto `sha256_short`, tls `expand_short`).
15. **A spent Budget in a loop.** When: a loop ticks and the ensures bounds `old(b).n() - final(b).n()`. Move: `let ghost b0 = b.n();`, the invariants `b0 == old(b).n()`, `b0 >= ..` and `b0 - b.n() == <work so far>`, and in every ensures the lower half too (`0 <= old(b).n() - final(b).n() <= x`): without it a caller cannot subtract. Example: `tls::config::free_chains`, `mark_schemes`.
16. **The last case of a nested loop's forall.** When: `forall|g, bb|` over finished outer rounds holds only because the inner loop's forall covers `g`. Move: before `g += 1`, an `assert forall .. by { if g2 == g { assert(<trigger at g>); } }`. `ctmir::declass::push_declass` had none and failed only after two unrelated modules were deleted (c31c9658f).

## Pitfalls that look like success
- `scripts/dev.sh CRATE/MOD` checks that file only, not the modules under it (`h3/conn` is `conn/mod.rs`), and runs without `--no-cheating`: run `scripts/quick.sh CRATE` before a push.
- `global size_of T == n` is an axiom to Verus. Leave the size symbolic (a max of the `size_of`s) and check the number with a rustc `const` assertion.
- A clause that proves at once over many fns may say nothing: ask what would make it fail (docs/rca/2026-12-22-ask-not-reported.md).
- Code the secret-reach check reaches: no `mem::swap`, `swap_remove`, `Vec::pop` on a Vec that holds a secret, and no drop of an `Option` of one on an unwind edge.

## Measure
- `scripts/quick.sh CRATE/MOD/FN` while proving; `scripts/rlimit-seeds.sh CRATE 5` for all five seeds of a crate; `scripts/prepush.sh CRATE..` before offering a merge.
- Under 5M on every seed is comfortable. 5M to 8M passes but will drift after the next merge, so split it. At or over 8M on any seed is a failure.
- Always measure the parent and every new helper. A split that moves cost into a helper only relocates it.
- Check the exit code, never the output tail.

## Adding to this file
Found a move that worked and is not here, or a pitfall in one that is? Add it: when it applies, the move, one example with its fn, commit and
rlimit before and after. Say what you did not measure.
