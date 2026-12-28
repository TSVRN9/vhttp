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
4. **`hide(ctx)` in the helper.** When: a big context predicate (`gctx`, `desc`, `agree`, `insn_at`, `ctx_of`) is in `requires` but the helper only needs to forward it. Move: `hide(gctx);` first line, then call the underlying lemma, which gets the facts back from its own `requires` (`lemma_p_rem_r2`). Examples: a744bd03 (`ctx_of` hidden), 48c561c6 (`insn_at`). Pitfall: hiding a predicate that the body needs is a failure, not a speedup. 12a57a83 removed `hide(desc); hide(agree)` from `lemma_two_alu_mov_a` and 4885d0bd dropped `hide(alu_res)`, so measure each hide and delete the ones that do not help.
5. **Make the spec opaque.** When: a spec fn's body is a large forall or recursion that Z3 keeps unfolding. Move: `#[verifier::opaque]`, with `reveal` only in the lemmas that need the body (a744bd03 `term_map`; `nar_ok`, `refine_*`, `rel_ok`). Add a small `lemma_x_step`/`lemma_x_init` for loop invariants (decl_bind.rs `scanned`, `lemma_scanned_step`, commit 67386236). Pitfall: the first attempt e6a6d5ea was reverted (a374c2c8: `lemma_scanned_step` 8.26M); the retry added an explicit `assert forall ... by { if q == s {..} }` step proof. I did not confirm its final measurement.
6. **`#[verifier::spinoff_prover]`.** When: a fn is fine alone but drifts when the module or crate grows (shared-context cost, seed-dependent). Move: add the attribute so it runs in its own solver process (3ab237ea `lemma_agree_gpr_ctl`, 712e3fbe, `decode_pn`). Pitfall: a band-aid on an over-large lemma. `lemma_keep_exec` stayed 12M on 3 of 5 seeds under spinoff until it was split (technique 1). Split first.
7. **Minimal-`requires` sibling for the hot step.** When: an `ensures` needs few of the facts the parent carries. Move: a context lemma that establishes them once, plus a spun-off step lemma that takes only what it needs (3eaffd1d: `lemma_run2g_j` 8.77M into `lemma_run2g_ctx` + minimal `lemma_run2g_j`, all under 0.45M on 5 seeds). Also `lemma_root_seed/ent` taking `k` and the seed facts (48c561c6).
8. **State needed bounds in one assert before the arithmetic.** When: an overflow/arith check passes on some seeds only because the facts are implicit in lemma ensures (`decode_pn`, 2026-12-09-decode-pn-seed.md). Move: one `assert(a <= b && b <= MAX && c < w);` right before the op, plus spinoff_prover.
9. **Shrink what a caller sees.** When: a callee's body pulls a huge prelude (e.g. an unrelated vstd `extend_from_slice` spec reordering declarations). Move: keep call graphs of hot fns small, and do not rely on declaration order. The `smt_order_anchor` stop-gap only pinned one path (RCA 2026-11-16). Unverified here: trigger annotations (`#[trigger]` choices) as a fix, and `broadcast` group changes. I found no commit evidence for either.
10. **Take `hide`s out.** When: a thin lemma, or one that only passes facts on, costs millions, and `--profile` shows next to no instantiations of user quantifiers. Why: each `hide(f)` adds a case to the function's own fuel axiom (`<fn>_nondefault_fuel_definition` in the `.smt2`), which Z3 splits on; in `lemma_out_as` (a helper since removed) it was instantiated 244,489 times. Look: `--log smt --log-dir D`, then `z3 smt.qi.profile=true D/<fn>.smt2`. Move: delete all the `hide`s of the function and measure, then put back only one that pays. Examples (crates/x86, commit 042bbe33): `tv_fun::lemma_call` 10.8M with 8 hides, 0.07M with none; `tv::lemma_table_sound` 11.2M to 0.15M; `tv_mx::mx` 6.1M to 0.8M; `mem::check_mem` 4.3M to 0.2M. Pitfall: it is not a rule. Of 100 x86 fns over 2.5M, 52 got cheaper without hides and 48 got dearer, 30 of them past 12M: bodies that unfold `exec` or a large `match` need theirs. So try it per function and keep the cheaper form. Measured on seed 0 only.

11. **`opaque` on your own spec fns in place of `hide`s in every proof.** When: new code whose predicates are passed on by many lemmas. Move: `#[verifier::opaque]` on the predicates, `reveal` where one is opened; keep `hide` for definitions you cannot change (`run`, `step`). Example (crates/x86 `ef_sim`): `lemma_even`, `lemma_at_end` 10.6M to 12M with 10 to 17 `hide`s, each below 5% of 8M after. Seed 0 only.
12. **No quantifier over a name bound by a tuple `let` in an `ensures`.** When: a caller cannot use `forall|n| P(#[trigger] f(n))` for a variable `n`, though the same instance at a constant works. Why (inferred from what fixed it, not read off the SMT file): with `let (e, f) = (..)` the trigger goes through a projection of the tuple. Move: write the expressions out in the `ensures`. Likewise name an inner `exists`: in `forall|n| exists|k| Q(k, f(n))` the goal has no ground `f(n)` to match (`whole::fits`, now `some_run(.., f(n))`).
13. **Try a new proof with no `hide` at all, then add one at a time.** When: a short proof over opaque predicates runs out of rlimit. Why: a `hide` is no free cut. Measured in crates/x86 `ef_seg::thm_seg_mir`: over 12M with five
    `hide`s, 0.2M with none; one `hide` of a spec fn whose body builds closures (`ef_go::spot`) took a two-line lemma from 0.04M to 3M. I did not find the reason in the SMT file. Keep the `hide` of a large recursive body the proof meets
    (`step`, `run`): `ef_go::lemma_mir_stop` runs out without it, `lemma_dies_early` takes 0.1M with `hide(run)`, 7.7M with `hide(leads)` beside it, and runs out with neither.
    Measured again on `ef_ret`/`ef_back` (61 lemmas over opaque predicates, about 100 `hide`s): five lemmas at 117% to 150% of 8M with them, at most 23% without any, and under 3M on
    five seeds. In `ef_call` it helped all but one lemma, which then failed on three seeds of five and kept its `hide`s; in `ef_sim` three proofs over recursive bodies ran out. So: strip a file, measure on five seeds, put back per lemma.
14. **Assert the trigger term alone first.** When: `forall|i| #[trigger] A(i) && B(i)` is known and `assert(A(i) && B(i))` fails, or holds in one build and not in the next. Why: the goal is `!A(i) || !B(i)`; if Z3 picks `!B(i)`
    first, `A(i)` is no relevant term and nothing matches. Move: `assert(A(i)); assert(B(i));`. Example `ef_cut::lemma_same_up`: passed `dev.sh`, failed `quick.sh`, passes both since.
15. **Give the arithmetic its own lemma over numbers only.** When: a proof over sequences, maps or an arena runs out on an assertion that is about a few integers. Why: the quantifiers of the context are matched again for each
    term the arithmetic makes. Move: a lemma that takes the numbers and nothing else. Examples (crates/x86, seed 0): `ef_same::bared` over 12M to 0.29M with `lemma_low_sum` and `lemma_bared`; `ef_call::lemma_even` 11.3M to 2.5M;
    `ef_left_x::lemma_sp_at` 10.4M to below 1M; `ef_apart::lemma_far`, a `bit_vector` proof at 12M, to below 1M with integer lemmas.
16. **Name the big quantified fact.** When: a lemma restates a long `forall` or `exists` in its own body, a loop invariant or an `ensures`. Move: a spec fn for it and a lemma that gives it; `opaque` if callers only pass it on. Examples:
    `ef_ret::thm_back` over 12M to 1.4M (a nested `forall`/`exists` made opaque), `ef_left_x::lemma_sp_at` 7.45M to 2.34M (the predicate opened in a lemma of its own). A `forall` whose trigger is one conjunct of its body fails as a
    postcondition until the body has a name (`ef_ahead::from_x`). Seed 0.
17. **A missing `requires` can look like an exceeded rlimit.** When: a call in a loop or a long proof runs out and no split helps. Look: assert the callee's `requires` one by one before the call. Example: `ef_back::lemma_done_mid`, 12M with one
    condition missing, 0.23M with it.
18. **An or-pattern in a spec `match` must not bind the variables of a trigger.** When: `forall|..| #[trigger] f(..)` over `match x { A(u, v) | B(u, v) => .. }` is never instantiated. Move: one arm per variant (`ef_was::is_told`).
    The same with `A(x) || #[trigger] B(x)`: split the cases.

15. **A big recursive exec fn that dispatches: each new arm in a fn of its own.** When: every new arm of a `match` makes the whole dearer. Move: mutually recursive fns, one per arm, `decreases fuel, 2nat` in the dispatcher and
    `decreases fuel, 1nat` in the arms. Example `tv_term::bin` (crates/x86): two arms more took it from 1.07M to 6.3M; with `bin_cy` and `bin_km` apart it is 3.78M. Seed 0 only.
16. **A pass that only adds, in front of a proved function.** When: a proved walk or checker needs one more fact, rewrite or case. Move: a fn whose `ensures` is "whoever satisfies the old input satisfies the new one", called before; the proved
    function stays closed. Examples `ef_same::parted`, `ef_inner::within_x`, `ef_ahead`. The new proof is one lemma of monotony, and the old costs do not move.
17. **One element in a lemma, not in `assert forall`.** When: `assert forall|j| .. by { big case split }` runs out. Why: every hypothesis of the function is in the context of each case. Move: a lemma about one `j` with only what that needs;
    the `forall` calls it.
18. **Say what `old` was in the loop.** An exec loop over `a: &mut Arena` forgets everything that is not in its invariant: `let ghost a0 = *a;` before, and `a0 == *old(a)`, `a.wf()`, `ext(a0, *a)` in it. An `ensures` about `old(a)` fails after the loop
    otherwise, with a message that points at the `ensures`.
19. **A cost that depends on what else is verified.** `ef_cut::lemma_mac_next` took 1.25M alone and 11.47M in a batch of 20 modules, same seed. So a number from one module alone is no evidence for the crate: measure at the end in one run of the
    whole crate, and split what is over the limit there.

15. **State the length of a sequence that a quantified `requires` ranges over.** When: a thin lemma passes `opers(.., three(cp), 3)` on to one that says `ds.len()`. Why (inferred from the fix): the goal's `3 == three(cp).len()` is not
    ground until the spec fn is unfolded, and Z3 searches elsewhere first. Move: `let ds = three(cp); assert(ds.len() == 3);` before the call. Example `ef_haul::lemma_values` 10.3M to 0.3M (seed 0).
16. **Wrap a definition you cannot change in an opaque one of your own.** When: proofs only pass `term(..)` on, and `hide(term)` costs more than it saves or drifts by seed. Move: `#[verifier::opaque] spec fn tm(..) { term(..) }`, `tm` in the
    statements of the new lemmas, `reveal(tm)` in the few that open it. Example `ef_haul::lemma_haul_call` 10.0M to 10.4M under spinoff with `hide`s, 0.3M so, the whole module at most 4.02M on five seeds. In that module the one `hide` that paid was `oper`, a large
    `match` under `opers`: `lemma_copy_no` 6.0M to 0.16M.

## Measure
- `scripts/quick.sh CRATE/MOD/FN` while proving; `scripts/rlimit-seeds.sh CRATE 5` for all five seeds of a crate; `scripts/prepush.sh CRATE..` before offering a merge.
- Under 5M on every seed is comfortable. 5M to 8M passes but will drift after the next merge, so split it. At or over 8M on any seed is a failure.
- Always measure the parent and every new helper. A split that moves cost into a helper only relocates it.
- Check the exit code, never the output tail.

19. **`hide` of a spec fn that the query never mentions crashes Verus.** When: `internal error: generated ill-typed AIR code: use of undeclared variable fuel%..`. Move: delete the `hide` it names. Seen in crates/x86
    `ef_hole` (`begun`), 0.2026.10.04. In the same module `lemma_st_by` ran out with four `hide`s and took below 0.35M with none (technique 13 again).

## Adding to this file
Found a move that worked and is not here, or a pitfall in one that is? Add it: when it applies, the move, one example with its fn, commit and
rlimit before and after. Say what you did not measure.
