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
   What it costs (cl-gatespeed, 2026-12-27): a Z3 process per fn, which Verus writes the whole context to again, about 0.6 s of CPU each
   in quic before anything is checked; 154 one-line lemmas of one module took 90 s with it and 2.3 s without. Do not add it to a cheap
   lemma by habit, or in a generator. It is not free to remove either: a fn that joins its neighbours can get several times dearer
   (`ack_runs::lemma_low_least` to 9.4M), and crypto got slower without it. Compare rlimits of the whole crate, not of the fn.
7. **Minimal-`requires` sibling for the hot step.** When: an `ensures` needs few of the facts the parent carries. Move: a context lemma that establishes them once, plus a spun-off step lemma that takes only what it needs (3eaffd1d: `lemma_run2g_j` 8.77M into `lemma_run2g_ctx` + minimal `lemma_run2g_j`, all under 0.45M on 5 seeds). Also `lemma_root_seed/ent` taking `k` and the seed facts (48c561c6).
8. **State needed bounds in one assert before the arithmetic.** When: an overflow/arith check passes on some seeds only because the facts are implicit in lemma ensures (`decode_pn`, 2026-12-09-decode-pn-seed.md). Move: one `assert(a <= b && b <= MAX && c < w);` right before the op, plus spinoff_prover.
9. **Shrink what a caller sees.** When: a callee's body pulls a huge prelude (e.g. an unrelated vstd `extend_from_slice` spec reordering declarations). Move: keep call graphs of hot fns small, and do not rely on declaration order. The `smt_order_anchor` stop-gap only pinned one path (RCA 2026-11-16). Unverified here: trigger annotations (`#[trigger]` choices) as a fix, and `broadcast` group changes. I found no commit evidence for either.
10. **A trivial lemma over a big spec hits the rlimit: look for `hide` and `seq![..]`.** When: `--profile` says "Observed 0 total instantiations of user-level quantifiers". Every fn with a `hide` or `reveal` gets one more axiom, `<fn>_nondefault_fuel_definition`, over all fuel ids; in `shell::critic::account::lemma_deaf_acts` (over `master.rs`) it was 368,718 of 382,459 instantiations. Without hides the body of `act_ok` unfolded to the crypto instead. Move: no `hide`; one lemma per conjunct of the goal, so that each query has little to unfold, and entries (`s.len() == 3 && s[0] is Opened`) in place of a `seq![..]` literal, which brings in the array axioms. Six lemmas of `critic::master_runs` went from rlimit exceeded to verified by dropping their hides alone. In `critic::hello` a lemma of two calls ran out with two hides and passed without; and a lemma that combines others passed once it was generic in the concrete datagram (`d` and an opaque fact about it as parameters, the constant put in by a last lemma that calls only this one). Where a lemma only hands a clause on (`forall|i| act_ok(..)`), let it hand on an `#[verifier::opaque]` name for it, revealed where it is proved and where it is used; the same for a concrete byte string or key (`critic/alert.rs`: `acts_fine`, `b_tp`, `sealed_as`). For a conjunction over constants, one lemma generic in every argument goes from the conjuncts to the whole (`lemma_packet_is`). Pitfall: a passing neighbour's edit can flip such a lemma, so one green run says little. To see the internal axioms: `--log-dir D --log smt`, cut the file after the `(check-sat)`, `z3 smt.qi.profile=true`. Not measured: rlimit counts, other seeds, crates with a small spec context. In quic (`conn_vocab::critic::lemma_poll_sends_other_bytes`) the same axiom was 106,095 instantiations: splitting the lemma with its 20 `hide`s kept each part over 8M, and deleting the `hide`s took it from 9.9M to 0.4M. So delete them before splitting.
11. **Facts over a concrete run: folds by name, clauses by generic lemma.** When: a history of a dozen events is written out and a large predicate over it must hold (`shell::critic::get`). Move: give each fold's value after `n` acts a closed form (`got(r, n)`, `packets(r, n)`) and prove it by induction with one `lemma_each(i)` that lists the indices; prove each clause from those; and go from clauses to the predicate in a lemma generic in history, config and account, with the clauses under `#[verifier::opaque]` names. To talk about a prefix of the same history, put the cut into the run's own record (`cut(r)`) and let the fold lemmas ask for `within(r, n)`: every lemma then serves both. Three lemmas of `get::asleep` ran out at rlimit 4 where one body held both the concrete run and the spec's unfolding, and passed once the step was a generic lemma (`lemma_newest`, `lemma_sent_active`, one `reveal` per lemma in `lemma_cut_*`). Not measured: how close they were.
12. **To refute `forall|d| !p(.., d)`, name the witness, behind an opaque copy of `p`.** When: `!asleep_ok(..)` must follow from one owed thing, and `p` (`master::owes`) is a `match` over twenty large specs; asserting `p(.., d)` where the facts are costs 8M to 12M. Move: an `#[verifier::opaque]` spec `in_debt == p`, one lemma that reveals it and gives `!forall`, and one tiny lemma per case that reveals it and proves `in_debt(.., Case)` (`lemma_debt`, `lemma_reply_debt`). Put all the tiny lemmas in one module with few `use`s (`shell::critic::debt`): the same bodies cost, seed 0, `lemma_reset_owed` 7.6M in `critic::fixed` and 0.79M there, `lemma_echo_owed` 9.4M in `critic::stuck` and 2.4M there.
13. **Named result, opaque statement, one-line glue.** When: a lemma both computes a long value and shows an `exists` over it, and hiding the pieces does not help (`tls::rfc8446_inv::lemma_flight_rfc`: 7.45M on one seed, 9.1M after moving the messages alone out). Move: one lemma for the value (`lemma_flight_wire`), one for the predicate (`lemma_flight_built`), one that turns witnesses into the opaque statement (`lemma_sent_intro`), and have the caller see only the opaque statement, never the `exists`. After: 5.5M (seed 0). Pitfall: `hide(f)` where the lemma can no longer reach `f` crashes Verus ("undeclared variable fuel%f"); delete that hide. Spun-off lemmas run in parallel, so the last "verifying" line need not be the culprit.
14. **Take the `hide`s out.** When: a fn with two or more `hide(..)` is dear, or any trivial assert in it costs millions. Any `hide` in a fn adds one quantifier over all the crate's fuel ids (`nondefault_fuel`), which Z3 can instantiate for each id at every restart: 58112 times in `tls_call`. Move: delete all the hides, measure, and put back at most one. What must stay closed is better `#[verifier::opaque]` at its definition, or bundled into one opaque predicate (`tls_called`). Measured on seed 0 with `dev.sh` (crates/quictls/src/qsg): `tls_call` 138% of 8M with 7 hides, under 35% with 0 or any 1; `lemma_walk_moved` 67% to 2%; `lemma_rx_moved` 53% to 1%. Pitfall: not always. `pump_refeed` rose from 81% to 99% without its one hide, so measure. Which one to keep is no guess either: try each alone (`dev.sh CRATE/MOD/FN`, 8 s a run), other specs the fn's `ensures` or callees name too. `quic` `add_built_b`: 86% with ten hides, 91% with none, 27% with `packets_len` alone, 150% with `crypto_fits` alone. `quictls` `accept`: 118% with none, 78% with `accept_failed`, 38% with `rfc_initial_keys` alone. `shell::why_run::lemma_led_known` 10.1M on seed 4: split first with 13 hides, its step ran out (150%) though each premise of the last call took 0.7% alone; the split with no hide 16%. `shell` `UnitsG::deliver`: 98% with none, over 150% with `hide(slot_on_paths)` and `hide(path_of)`, 32% with none once two steps were lemmas. So take the hides out before you cut, and add none to the pieces.
15. **Look at the instantiations before guessing.** When: splits and hides do not explain the cost. Move: run Verus with `--log smt --log-dir D`, then `z3 smt.qi.profile=true smt.qi.profile_freq=100000000 D/<fn>.smt2`, and sort the `[quantifier_instances]` lines. `on_secrets` (76%) showed `crypto!sha256.add32`: a `reveal` in its body unfolded the key derivation. A wrapper fn `pair_b` that returns the opaque form took it under 35%.
16. **One-step lemma beside a hidden recursion.** When: a caller unfolds a recursive spec fn once and Z3 unfolds it again. Move: a lemma whose ensures is the one step, `hide` the recursion in the caller. `protect_kept_kp_c` with `lemma_keyed_kp_step`: 73% to 64%.
17. **Name the sequence fact and prove its push alone.** When: a recursive proof carries "strictly rising, each entry from a or b" over a growing Seq. Move: an opaque predicate and a push lemma over plain Seqs, no recursion in it. `lemma_keyed_rises` with `rises`/`lemma_rises_push` (quic p4d_order.rs): 97% to 11%.
18. **Collect a machine's theorems in a wrapper that hides the machine.** When: a lemma calls several theorems on one step and then does unrelated bookkeeping. Move: one lemma with the machine hidden gives only the facts needed. `lemma_out_called` with `lemma_called_sends` (quictls out.rs): over the limit after an unrelated edit, 14% after.
19. **Cost arithmetic with a product or division in its own lemma.** When: an exec fn's cost ensures unfolds `((len + 31) / 32) * (3 * il + 1000)` beside byte facts; it is cheap until one seed takes the nonlinear path. Move: a lemma over nats for the inequality, `hide` both cost fns in the exec fn. `expand_12` with `lemma_expand_work` (quictls keys.rs): 0.55M on four seeds and 12M on seed 1 after a merge that did not touch it; 0.97M after (seed 0; `expand_16` had the same shape).
20. **A list loop on an opaque "from here" spec.** When: a loop's invariant carries the recursion of a list parser and each turn unfolds it beside sequence algebra. Move: an opaque `x_from(b, at, acc)` = the spec's answer given what was read, and one `assert(..) by { reveal(x_from); .. }` per turn saying how one element steps it. Example: `tls::ch_ext::parse_sn_list` 12.0M on seed 2 (1.3M to 4.3M on the others) to 0.8M on seed 0.
21. **Split the invariant from the sums, and hide the sums in the parent.** When: a preservation lemma shows a shape invariant and counts at once. Move: one lemma for the shape, one for what the step adds to each count, `hide` the count fns in the parent. Example: `recovery_inv::lemma_pres_push` 7.5M to 2.4M. Pitfall: in the narrower lemma name the element (`assert(old.cc.contains_key(r.path))`); the old context had made it by luck.
22. **One `hide` may cost more than none; try the set.** `conn::ping_start`, dev loop: none 80%, `hide(ack_ok)` alone 108%, `hide(Connection::wf)` alone 70%, both with `spec_frame_bytes` and `spec_frame_type` 18%. Against entry 14: measure both.
23. **After a relation gains a conjunct, prove its witnesses.** `scripts/dev.sh` does not recheck the users of a changed spec: `sat.rs`'s trace failed only in the full run. Run every `sat*`/`*_rejects` module that names the relation too.
24. **Drop the hides, one at a time.** When: a fn or lemma with several `hide(..)` is near the cap or its seeds differ. Any `hide` in a body adds an axiom quantified over every spec fn of the crate, which Z3 instantiates again on each case split (`_nondefault_fuel_definition` in `z3 smt.qi.profile=true`; Verus's `--profile` does not show it). Move: measure without all of them, then without each; keep only what pays. `quic::Connection::add_built_b` 5.4M to 2.4M, `add_spaces_b` 5.5M to 3.0M with none left (seed 0). Pitfall: many bodies need them: `migrate_to` got worse without, `h3::request::RequestStream::on_data_b` went from 4.9M to 21.6M. For a spec hidden in many places, `#[verifier::opaque]` with `reveal` where it is read has no such cost. Measured on one trivial `assert` in `tls::flight_rest_b` (seed 0): 0.08M with one hide, 1.35M with two, 1.7M with four, 2.2M with eleven, 1.0M with eleven and `spinoff_prover`. So a second hide is what costs, before any proof is done.
25. **Pass a state on as one opaque fact.** When: a fn's `requires` is a list of 20 or 30 facts it only forwards to the lemma that ends the step, over large ghost records. Move: `#[verifier::opaque] spec fn step_pre(..)` holding the list; the caller reveals it to establish it, the last lemma to use it, and the fn between sees one term. `UnitsG::put_back` 5.4M to 1.8M, `transmit_unit` 5.8M to 0.9M (crates/shell/src/units_g, seed 0). Pitfall: `reveal(Self::f)` is refused; write the type's name. `UnitsG::pump_unit` 97.5% to under 50% (dev.sh, seed 0) once its call, the `holed` of what it took out and its closing lemmas were a fn and two lemmas (`pump_call`, `lemma_popped_holed`, `lemma_pump_done`).
26. **Give each arm of a dispatch its own fn, with the whole contract.** When: a `match` ends in calls whose contracts are already the caller's, but one arm proves its own. `UnitsG::datagram` 7.7M on its worst seed to 1.7M (seed 0) once the arms with no slot became `undelivered`.
27. **A loop's invariant as one opaque predicate, stepped by a lemma.** When: a loop's body only passes a dozen predicates on, and the fn stays near the cap even with the body in its own fn. Move: put them in `#[verifier::opaque] spec fn at_step(&self, start, k, ..)`; the body reveals it before the call, a `proof fn` with its own query takes the call's ensures to `at_step(k + 1)`, and the exit reveals it once. A loop's cost arithmetic goes the same way, into one opaque quantity (`x_fed`) with a step lemma. `H3ServerG::feed_all` ran out at 12M on seed 1; its body alone in `feed_one` left 12.2M in dev, `hide` of the same predicates 10.8M, the opaque `fed_to` 0.5M.
28. **A scoped `assert .. by` states everything the rest needs.** When: you wrap a lemma call in `assert(P) by { lemma(); }` to keep its other facts out. Pitfall: a fact left out of `P` is not an error at once; Z3 may find it again under some seeds. `lemma_fed_facts` passed five seeds, then failed (17M) after a merge, for one implication missing from `P`; stated, it takes 0.04M.
29. **Find where the cost is before cutting.** When: always, for a fn over 4M. Move: in a throwaway tree put `assume(false);` before one top-level statement at a time and measure each: the cost up to there. A jump names the statement; then `assert(one precondition); assume(false);` before it names the precondition. If even a trivial assert there is dear, the cost is the context (moves 24, 25), not that statement. Never commit such a tree.
30. **Few branches in one query.** When: a fn updates a record field by field under several `if`/`&&`. The query holds every combination. Move: two or three tiny fns, each with a struct-update `ensures`. `h3::section_dec::va_push` 6.7M to 0.5M; hides and `spinoff_prover` made it 9M and 12M. One `if on { q.push(x) }` before a long closing proof is the same case: `IdQueue::push_if` took `deliver_at_head_b` from 5.0M to 3.9M (five seeds), but made `apply_send`, whose proof reads the branch, run out.
31. **State products as atoms, once.** When: a budget or limb proof mixes products with linear sums or carries. Move: one lemma takes the exact product expression and gives plain sums, called first; a second lemma sees the sums and not the carry equations. `h3 send_response_b` 5.3M to 3.5M; `crypto::mont`: `limbs_to_be` 6.0M to 0.5M, `mont_mul` 5.5M to 0.3M, `lemma_row_close` 3.3M to under 0.4M with `lemma_row_sums` at 1.3M (five seeds).
32. **In crates/crypto, split proofs, not exec code.** Step counts are pinned (`tools/ct-driver/expected-steps.txt`): an exec helper in `expand_key` (`g_word`, b2cc5af44) added 80 steps to `aes128_encrypt_block`, which expands its key, and failed `scripts/ct-check.sh`; `prepush.sh` runs it now.
33. **Cut an exec fn where its state has a name.** When: an exec fn of several calls is over the cap though each call is cheap: every callee's ensures is in scope for all that follows. Move: put each group of calls with its proof block in a fn whose ensures are what the rest reads, bundling facts only a later lemma reads into one opaque spec fn (`shell::server::sent_quiet`). `Server::turn` went from 11.7M to 3.0M when its two halves and their closing lemmas moved to `halves`; `second_half` from 9.2M to 2.0M with `work_rest` (seed 0, dev.sh). Four new plain ensures on `transmit_touched` had put its other caller, `Server::part`, over the cap; bundled it took 7.7M, and 5.2M with its closing lemmas in one (`lemma_sched_part`).
34. **Before you thread a missing fact through a spec, ask who reads it.** `wake::ready` asked for the connection's clock, which no TLS step's spec mentions. Its one reader was the AEAD limit's close, and one more clause on `Connection::close` made the clock unnecessary.
35. **A witness in an `exists` must be pinned to the run.** When: a statement says "some step did X" and proves without effort. Move: name the step's index in the run and read both its sides off `run[k]`, `run[k + 1]`; then ask of each field of those views what stops an invented one (the clock was free inside a turn: `units_frame`, `on_clock`, `flushed::spent_at`). Such a fact goes into `run_ok` through `step_ok`, and costs one `requires` per `lemma_unit_preserves_*`.
36. **An early return pays for the whole contract.** When: an exec fn with a long `ensures` leaves early with the state unchanged and proves it inline. Move: a `proof fn` for that exit, whose ensures are the contract's conjuncts about the state (as the lemma that ends the long path has). `shell::server::Server::part` 6.9M to 5.4M (`lemma_part_none`, dev.sh, seed 0); there an opaque predicate for the newest conjunct had gained 0.1M.
37. **Take out the arms that add up.** When: `assume(false)` in each arm in turn (move 29) shows that every arm of an exec fn adds its own third of the
    cost. Move: one lemma per arm, stated over the two states and nothing of the call (`lemma_gated_dropped(o, ..)`, where the state did not change, has one state).
    `quic::Connection::on_gated_one_b` 5.8M to 4.4M in dev (seed 0; 7.6M on seed 2 before). The end of a long fn is such an arm too: `Server::turn` had 7% of the
    cap before its closing proof block and 71% after it; the block in `lemma_turn_end` leaves 47%. Not measured: what the lemma's long `requires` costs under other seeds.
38. **A fact that survives several steps, stated after each.** When: a fn runs the same step two or three times, and an `ensures` compares its end with its
    start (`acks_due` fell). At the exit Z3 tries every combination of which steps did something. Move: assert the fact against the start after the middle step, and
    drop the lemma calls after the last step that no `ensures` needs. `quic::Connection::add_spaces_b` 79% to 27% of the cap in dev (seed 0; 7.4M on seed 2 before).
    Moving its longest proof block into a lemma alone gained nothing: `assume(<one exit's condition>)` (move 29) named the exit that cost.
    So can a small `assert(P) by { if .. { assert forall .. } }` between two lemma calls: `quictls::QuicServerG::ev_send` 85% to 63% once it was a lemma (`lemma_pp_before`).
39. **"Resource limit exceeded" on a small lemma over a big spec: look for a missing fact first.** When: a merge or an edit gave the spec a clause. A proof that lacks a fact searches until it runs out. Move: compare the spec's clauses with the lemma's `requires` before splitting. After the cl-theorem merge 16 of 19 such failures in `shell::critic` were a `requires` without the new clause; with it they passed as they were.
40. **Name what an `exists` with a `forall` inside is about.** When: its negation is in a query. `!acks_news(a, ps)`, with trigger `a[i], ps[j]`, gives a new `a[n]` for each `a[i]`: a matching loop. Move: a named spec fn of the witnesses as the trigger (`master::news_at(a, ps, i, j)`), and in a lemma's premise the witness itself, not the negation (`critic::acks::lemma_acks_without_end_rejects`). Not measured.
41. **A nested struct in a field costs every query that sees the outer one.** Move: a wrapper whose field is private to its module, with `closed` specs; the attribute `opaque` on the predicates alone is not enough. `h3::uri::Uri` in `section_dec::ValAuto`: `str_start_b` over 12M to 4.5M, `va_push_num` 8.6M to under 3.8M (seed 0). Pitfall: `hide` of a fn that is `opaque` already can make Verus panic.
42. **After a merge, `diff` the contracts before the proofs.** A merge that verifies can have dropped an `ensures` both parents' callers no longer read. Compare every
    fn's requires and ensures with both parents by a script and account for each line gone: the join of phase-cl-tlsland had lost `hs_done == old.hs_done` in nine fns.
43. **A concrete lemma in its own query.** `shell::critic::alert::lemma_a_plain_header`, two lemma calls on a constant datagram, took 8.26M in the module's shared
    process and 3.5M with `spinoff_prover` (seed 0); `quictls tls_step` went from 7.09M to 6.81M by dropping its only `hide`.
44. **An exec fn's end in its own fn, the old state passed as a ghost.** When: `assume(false)` (move 29) shows no one statement dear but a long `ensures`, each clause adding
    its part. Move: a private fn for what follows the last effect, that takes `Ghost(s): Ghost<Self>` and has the same clauses word for word, its `requires` the invariant of `s` and
    the last callees' ensures. `shell::server::Server::turn` 7.7M (seed 3) to 1.9M, its end `turned` 2.0M (seed 0); `spinoff_prover` alone had made it 7.4M from 6.3M.
45. **Two logs of one run: compare what both keep, and move the clauses over once.** When: a statement folds over its own list (acts) and the code's invariant folds over another
    (a log), with entries the other lacks. Move: a `norm` that drops those and blanks the fields no fold reads; prove each fold blind to it, by induction, once; then carry one opaque
    equation (`norm(raw(acts)) == norm(log)`) through the steps, never the clauses. `shell::heard_fold`, `heard_step::told_by`. A lemma that ran out there (`lemma_keys`, 98% of
    the cap in dev, seed 0) needed one lemma per arm of its `match`, the folds out of sight: 14%.
46. **Measured again: take the hides out before splitting (moves 14, 24).** `shell::story::lemma_story_on` 98% of the cap in dev with three hides and two `reveal`s, 3% with one hide;
    `lemma_after` 75% to 43% with none; `quictls::pump_run` 92% to 75%. The other way: `shell::heard_step::lemma_key_initial` ran out until the three key derivations were hidden (seed 0).
47. **A ghost kept across calls, not chosen again.** When: each call proves an `exists` anew, and the next must extend the last one's witness. A witness built on a `choose` over the whole run
    changes when the run grows. Move: keep the witness in the struct under one `#[verifier::opaque]` fact in the type invariant, and restate the step lemma from any start
    (`shell::wrote::lemma_wrote_from`, `bound`). It cost the exec fns of `shell::server` nothing (`Server::part` 64% in dev, seed 0).

10. **An opaque history relation with its own broadcast group.** When: a ghost history must be shown to go on through dozens of
    frames. Move: one opaque relation (`ld_sent(o, n)`, `ld_quiet(o, n)`, crates/quic/src/api_spec/ld_run.rs) named in each frame,
    with `broadcast` refl and chain lemmas and one from the leaf step, grouped (`group_ld_grew`). Frames then compose by themselves.
    Pitfall: `broadcast use` at the top of a module is paid by every fn in it. In conn/tx_build.rs moving it into the seven fns that
    need it took `add_spaces_b` from 98% to 77% of the cap and `data_datagram_b` from 90% to 79% (dev.sh, seed 0 only).
11. **Take the last step out of `&self`.** When: an exec fn requires `self.wf()` only to call one method, then works on local values.
    Move: the work on the locals goes to a free fn that takes the facts it needs as ghost arguments. `ping_start`
    (conn/tx_probe.rs) was over 8M in any order; with `place_ping` out of it both are under 25% (dev.sh, seed 0 only).
45. **Let-bind the witness of an `exists` over a pair or a tuple.** `assert(exists..)` on `made_at(h, c, l.ids[i])` failed until the pair had a name:
    `let w: (int, int) = ..; assert(l.ids[0] == w); assert(made_at(h, c, w));` (`shell::critic::get::whole`).
46. **One opaque premise, split by the goal's halves.** When: many tiny lemmas show `owes(.., D)` from the same five facts, and the goal is `debt && able`. Move: those
    facts in one opaque spec (`critic::debt::free`), one lemma for each half, a third that joins them; the tiny lemmas call that. 112% of 8M to under 49% (dev.sh, seed 0).
47. **A closure in a lemma must be the callee's text.** `filter(|x| ..)` over let-bound values is another function to Z3 than the same filter inside a spec fn. Move: a
    generic lemma whose arguments are the values, so that both sides hold one closure (`critic::get::asleep::lemma_kept`).
48. **After an exec call, `requires` with a `forall` or a map equality are what costs.** When: `assume(false)` before and after a lemma call shows the call itself dear. Move: prove
    those facts before the exec call, over ghosts it cannot touch, and give the lemma the record they are about in place of the whole state. `UnitsG::deliver` 9.2M in the
    whole crate; in dev 77% of 8M, 69% with the callee's `requires` scoped in one `assert .. by`, 52% with this. One `hide` more gained nothing.
49. **When premises are cheap apart and dear together, let the callee hand them over closed.** When: `assume(false)` after each `requires` of a lemma alone shows 1% each and the
    call 30%. Move: one `#[verifier::opaque]` spec fn of them, ensured by the exec callee that makes them and required by the lemma. `quic::Connection::commit_record_b` 64% to 53% in dev
    (7.0M on seed 3 before). What failed first: the lemma calls scoped in an `assert .. by` 67%, `spinoff_prover` no change, the premises asserted one by one 84%.
50. **After a join, look for what each side put first in a body.** Two parents that each added a cheap fact to one fn leave both in scope. `quictls::pump_run` 7.13M to 5.49M (seed 0,
    whole crate) with one parent's `lemma_wf` call scoped in an `assert .. by`. And a fn that passed on both sides can run out on one seed in the join alone (`shell::outs::lemma_told_sent`,
    seed 2; `critic::random::lemma_clocked_datagram`, 8.43M on seed 4 only): seed 0 of the joined crate says nothing of them.
51. **What a join did to the hides, measured (moves 14, 24).** Both parents verified; the join of their contexts did not, and most of what went
    over had hides. `quic::Connection::on_frame_b`: an empty body cost 5.4M with one hide, 0.5M without. `Connection::add_spaces_b` 9.2M to 4.3M
    and `quictls` `lemma_feed_stepped` 11.8M to under 4.7M, by taking all hides out. Where the hidden spec is the reason, make it `opaque` and
    reveal it in the lemmas about it (`allowed_conn_frame_err`, `space_done`). Seed 0 only. Counter-example: `add_built_b` still needs five.
52. **A callee's conditional ensures as one opaque bundle.** When: a fn ensures four `A && B && .. ==> C` that its one caller only passes on. Move: one
    opaque spec fn holds them (`Connection::none_left`), proved in a lemma, revealed in the caller, which still ensures them literally.
53. **A match arm moved out must hand back all it proved.** `on_arrived_b`'s `None` arm into `lemma_arrived_none`: 6.90M to 8.39M while the lemma
    ensured half of what the arm knew (the rest was proved again at the end), 6.09M once it also ensured the frame clauses (`paths_within`,
    `rs_left`, `moved_asked`, `n9_op`). Seed 0 only.
54. **A step made opaque by one parent is a missing `reveal` in the other's lemmas.** "postcondition not satisfied" at a call of a step lemma, in one
    arm only: look whether the merged relation names an opaque step there (`qs_reset_step`: shell goaway, wrote, dropped). And a witness that
    gained a wrapper (`rand_keyed(rnd, key)` for `rnd`) shows as an rlimit failure, not as a type error (shell closes, closed_why).
55. **What one exec helper hands the next, as one opaque fact.** When: a fn calls two helpers and the first's ensures are the second's requires, up to
    a `match`. `quictls` `seal`: per-arm calls or per-arm asserts made it dearer (7.06M to 8.43M and 7.54M); an opaque `sealed_as` ensured by
    `seal_one` and required by `settle_sealed` 4.47M, and `seal` lost its `hide` (which it could not lose before: over 12M).
56. **The `choose` of a step in the middle of a chain goes with that step.** `lemma_paths_receive`, whose optional refeed opened two big relations in one
    branch: 11.62M to 1.69M with the branch in `lemma_paths_receive_refeed`. Module runs, seed 0.

51. **Say a ghost record by equality.** When: a witness is described by a growing list of facts, and a review keeps finding a wrong one that meets them. Move: a step spec fn and its fold
    over the run; each lemma of the induction that builds the next witness also ensures `w2 == step(old, u, new, w)`; the fold itself never enters the proofs. A `choose` in the step may read
    only what is before it: take the least candidate, not one for the whole run (`shell::exact::place_of`). Make the step fn `opaque`: `shell::wrote::lemma_wrote_from` took 110% of the cap with it
    open and hidden there, under 24% opaque (dev, seed 0). And bundle what the induction carries under one opaque name: `shell::story::lemma_story_on` 150% to under 23% with `led_at`.
57. **An exec fn that ends by rebuilding a private `wf` with six quantifiers: a lemma from the old value to the new.** `quic::cid::LocalCids::on_retire` ran
    away under seed 4 only (1.0M to 1.5M under the others); `assume(false)` before its last `Ok(..)` gave 1.6M, so the return was what ran away.
    `lemma_retired(o, n, i)`, with `n`'s fields in its requires and `n.wf()` as its ensures: 0.2M to 0.2M on five seeds. The same for `issue`
    (2.6M to 6.8M over the seeds, then 0.1M to 0.1M). Making the relation with an `exists` opaque (`order_kept`) did not help.
58. **A caller whose lemmas' specs grew pays for relations it only passes on: hide them there.** `quictls::qsg::logrx::lemma_refeed_log` went from 64% of the cap to 149% when a lemma
    beside it gained an ensures; `hide(conn_inv); hide(kp_ok);`, with one `reveal(kp_ok)` inside the `assert .. by` that needs it, gave 66% (dev, seed 0). Hidden without that reveal the
    proof failed at 890%, so look at which precondition fails before undoing a hide.
59. **A new fact goes into a frame every op already states.** When: a clause must be kept by all of an API's ops (what was received stays as it was; the peer's limits are the
    fold of its frames). Move: a conjunct of an existing "same" relation (`pns_same`, `judges_kept`, `credits_sent`), not a new `ensures` on forty fns: only the ops that do change it
    are touched. `quic` cl-duvetjoin: `RecvPns::top` in `pns_same`, `grants` in `judges_kept`.
60. **A fact per frame in a predicate of its own.** Move: `#[verifier::opaque] frames_timed(fs, ..)`, `frames_retire(fs, ..)` beside the predicate on a packet, never one more conjunct
    in the one that every sender's proof opens (`ack_ok`). `collect_frames_b` 58%, `add_built_b` 79% in dev (seed 0).
61. **A clock or a parameter that a builder does not promise to keep shows as an rlimit failure.** `Connection::send_built_b` ran out (106%) and `add_spaces_b` failed until
    `lemma_tx_levels` ensured `now` and `local_tp` unchanged; then both were back where they were. Before splitting, list the fields the new clause reads and see who keeps them.
62. **An exec fn whose closing `ensures` is what costs: a lemma from the old state to the new, that takes the callee's contract as its `requires`.** When: `assume(false)` before
    the last `}` shows a third of the cost and the rest is the return. A split of the exec fn that kept half the clauses gained nothing (72% to 73%). Move: the lemma's `requires` are the last
    callee's ensures written over the entry before and after (`Streams::stop_sending_at`, `lemma_stopped_at`): 72% to under 24%. `Connection::on_datagram_b` with `lemma_dgram_relogged` 75%
    to 63%. An early return for the arm that changes nothing gained nothing by itself (72% to 78%). dev, seed 0.
63. **What a loop's list keeps, as one opaque fact.** When: the invariant holds eight `P(f0) ==> P(f1)` over a list that grows by one frame a turn. Move: an opaque relation of the two lists and
    a push lemma (`cid_frames_on`, `lemma_cid_frame_on`): `new_cid_frames` 78% to under 38%, `retire_cid_frames` 74% to 55% (dev, seed 0; 8.4M in the whole crate before).
64. **A `reveal` that no assert needs is paid by all.** `collect_frames_b` 89% to 39% without `reveal(Connection::tx_frame)`: the callee ensured the closed relation itself. Try each reveal out.
65. **Try the other seeds in dev.** `dev.sh` runs seed 0. A copy of tools/dev.py with `--smt-option smt.random_seed=N` in its argument list shows in 10 s what a five-seed run shows in half an hour:
    `RecvPns::build_ack` 17% on seed 0 and 73% on seed 1 after a first cut (8.5M on seed 3 in the whole crate); its loop's step in one lemma (`lemma_ack_step`) left 16% to 48% over five.

58. **Make a forgotten wipe fail.** When: a fn owns a secret buffer and can return early. Move: its owner makes the buffer and at once hands `&mut` to a worker that ensures
    `final(buf)@ == zeroed(n)` with no condition on the result (docs/areas/cl-wipeerr.md). A second fn boundary costs little: `crypto::gcm::open_in` 81% to 9% in dev without two of
    its three hides (5.6M in the whole crate, seed 0). Pitfall: `gcm_sel::open_sel_in` was 40% in dev and 11.4M in the whole crate; four sequence asserts and the unfolding of
    `spec_gcm_open` in two lemmas, the spec hidden in the body, took it below 5.6M there. `quick.sh CRATE` passes such a fn: read `target/quick/CRATE.json`.
    When the wipe is on one exit of a long fn, prove that exit's `ensures` in one assert before the wipe, and name what the wipe gave after it: `loader::load::load_end` 8.4M
    (seed 1) to 5.3M, five seeds. A fn of its own for the wipe did as well but is a new fn on the secret-reach check's list, which may not grow.
59. **The secret-reach check (tools/ct-driver/taint.txt) after moving secrets behind `&mut`.** It keeps one table a fn for all callers, blind to fields. What made it red in the loader, and what
    cleared it: `mem::swap` (global pointer; assign), `Vec::append` and `Vec::pop` (length write), a borrow of a part taken out of an enum (its tag flows back to every
    caller of the wipe: move the part into an owner fn, or give it a heap buffer of its own), an `Option` beside secrets (branch on a length instead). Two
    byteq fns with one body are merged by LLVM into one symbol, and ct-binary.sh then finds neither.
60. **Lend by `Option<&K>`, and no contract moves.** When: a fn copies a value (a key) only to pass on a part of it. `&A`'s deep view is `A`'s, so `[Option<&K>; 3]`
    and `[Option<K>; 3]` have one: change the parameter's type, and every `ensures` over `keys.deep_view()` and its proof stand as they were (`quic::protect::lend_keys`;
    `open_datagram_kp_b`, `unprotect_at_kp` with no proof line changed). To find the copies first, take the `Copy` derive off in a throwaway tree and read the compiler's errors.
61. **A `Vec`'s view says nothing of the block it left.** `split_off`, `append`, `remove` and a push that grows leave the elements' octets in memory no view names, so a
    `wiped(v@)` proved after one is true and useless. Keep secrets behind a pointer of their own (`tls::config::SigningKey`).
62. **A new fact about a witness said by equality (move 51): its own induction over the step fn.** When: the witness is a fold (`shell::exact::led_of`) and one more property of it is wanted. Move: a new
    module with "what one unit adds" read off the step fn (`lemma_unit_fed`, one arm per unit), a step lemma over plain sequences, and the induction; the old induction and its lemmas stay as they
    are. `shell::fed_once` (no TLS draw in two lives) and `shell::numbers` (no packet number twice) took one try each: most dear fn 49% and 44% of the cap (dev, seed 0).
63. **Do not reveal the step fn and the relation it must meet in one body.** `shell::lifted::lemma_lift_life` 150% with `led_next`, `acts_next`, `later` and `lives_are` revealed together; 49% with
    the step fn's two in a lemma of their own (`lemma_sent_step`), which gives the acts by `+` (dev, seed 0).
64. **A lemma over any `d: Duty` unfolds every arm: one lemma per constructor, the parent with the one spec hidden.** `shell::critic::debt::lemma_free_debt` ran out when an unrelated spec grew; split in three
    by groups of constructors it still took 122% to 150%, with 1, 5 or 13 `hide`s 115% to 150%; six lemmas with the constructor written out (`Duty::Reset(id)`) and a parent with `hide(debt)` 14 s
    for the module, each under 25% (dev, seed 0).
    A lemma that only joins a predicate's conjuncts wants no `hide` (move 14 again): `critic::alert::lemma_accounts_made` ran out with six, under 20% with none.
65. **An exec fn's `Some` arm in a lemma of the two states.** `quic::Connection::collect_frames_b` 96% to 32% in dev (8.07M in the whole crate before) with the packet it just made described by
    `lemma_packet_made`, and `make_packet` asking for less (seed 0).
66. **Scope the `reveal` of a step fn.** `shell::shut::lemma_shut_upto` 72% to 24% with `reveal(led_next)` inside one `assert .. by` and the filled case in its own lemma (dev, seed 0).
67. **A `hide` of what the fn cannot reach crashes the whole-crate run only.** `dev.sh` warns "hide(..) reaches nothing here": delete that `hide` before `quick.sh`. It does not name the fn: look for one with `hide(f)` whose `requires` reach `f` only through an opaque predicate that the body never reveals (`replies::lemma_owed_waits`, `told_ok`).
    A `hide` of an opaque fn does nothing and crashes the same way, even of one the `ensures` names (`Connection::lemma_added_from`: "use of undeclared variable fuel%.." in the log, no fn named; dev passed).
68. **A closed `wf` handed to pure lemmas: one opaque name for the facts they read.** `quic::RecvPns::lemma_held_why` ran out (150%) with `wf` and the lemma calls in one body; with `held_at`, revealed in one
    lemma each side, the module's dearest is what it was before (dev, seed 0). `(x - 1) as u64` at `x == 0` is no known value: write `x == 0 || ..`.
69. **Cut where the run ends and one step begins.** When: a lemma over `run[k]`, `run[k + 1]` calls a step theorem and then indexes into the result. Move: the indexing in a lemma of the two states and the step fn
    alone, `lemma_led_step` with one call to it in the parent. `shell::lifted::lemma_lift_life` 7.21M (seed 1); cutting off only its last three lines made it 143% in dev, this cut leaves 9% (seed 0).
70. **An exec fn of several like steps: the first ones in a fn, what they leave between them opaque.** `quic::Connection::add_spaces_b` 8.29M on seed 4 (4.0M to 4.1M on the others); bundling its transitivity
    lemmas alone left 7.6M; with the Initial and Handshake steps in `add_long_spaces_b`, and what only `lemma_nothing_added` reads of them in the opaque `long_none`, 0.8M and 2.2M (seeds 0, 1, 4). It ran out first
    for one missing fact (the instances of a `forall` in its requires): cut with `assume(false)` before every exit, and the error names it.
71. **Forward the run's statement closed.** `shell::lifted::lemma_lift_now`, two lemma calls with `server_ok_run` open in its requires: cheap on seeds 0 to 3, over 12M on seed 4. One lemma that hands over the two
    facts needed (`lemma_lives_at`) and one `hide(server_ok_run)` in each: under 0.8M on five seeds.
72. **A history written out as `seq![..]` costs again in every lemma that says it.** When: a witness lemma takes the history's parameters and calls it `h`. Move: make the history opaque, one lemma that
    says each event (`critic::retry_run::lemma_retry_events`), and let every other lemma take any `h` with the events it needs. `lemma_master_good_retry` and `lemma_id_now` ran out (150%); the module is under 50%
    (dev, seed 0), 17% without the lemma that opens Appendix A.2's Initial.
73. **A conjunction of negated predicates that two lemmas hand over: one opaque name.** `critic::get::whole::lemma_stray` 150% with `!opens_conn && !names_none && .. is None` passed as three facts, its callees split
    already; under 12% with the opaque `asks_nothing` (dev, seed 0).

74. **A lemma that carries a predicate from one record to another with the same fields: the fold's equality in a query of its own.** `shell::sealed::lemma_sealed_life` 150% while it proved
    `forall|k, g| keys_of(.., m, ..) == keys_of(.., l, ..)` inline, under 19% with that `forall` in `lemma_keys_life` and `hide(keys_of)` in the parent (dev, seed 0). And a lemma that opened a
    step's `choose` and used what it gave (`quictls::qs_sealed::lemma_tx_sealed_of`) ran out at 262%, under 28% with the opening in `lemma_tx_parts`; part of that was a missing fact (move 39).
75. **A statement over a run that reads a history: induct at the last history, not at each view's.** The relation at view `k` is then said of the final `h`, and nothing has to be carried from one
    history to a longer one; what is known of the view's own history is moved once, where a unit uses it (`shell::sealed::lemma_unit_sealed`, `lemma_told_idle`). One try, most dear lemma 19% (dev, seed 0).
76. **A new condition in a spec that dozens of lemmas unfold: opaque from the start.** When: one conjunct more in a big `match` or disjunction (`master::due_at`, `conn::owed_clear`). With `ack_room` open four lemmas of
    `shell::critic::debt` that never mention it went over the cap (101% to 150%); opaque, 25%, and one `reveal` in the critic lemma about it. `cids_clear` the same: `add_spaces_b` 150% to 40% (dev, seed 0). Not measured: other seeds.

77. **An induction over the run that must not see the run.** When: the step of an induction calls four lemmas over `server_ok_run` and then a step lemma with a long `requires`. Move: one
    `#[verifier::opaque]` spec of what the run says of one unit (`shell::credit::step_of`), one lemma that proves it, one that uses it: `lemma_within_upto` 115% of the cap to under 17% (dev, seed 0).
    `hide(run_ok)` there had not been enough. `step_of` serves every such induction (`causes`, `id_nums`).
78. **A critic lemma from `act_ok` to one arm of `frame_ok`: two lemmas.** `packet_allowed` and the arm unfolded in one body ran out (150%) in `critic::causes` and `critic::id_nums`;
    with "`frame_ok` and the frame's kind give the named clause" in a lemma of its own, 5% (dev, seed 0).
    `critic::timers::lemma_pto_unconfirmed_rejects` (7.51M after a merge, seed 0): `hide(pto_at)` alone 96%, no hide 108%; with two small lemmas split off and both `act_ok` and `pto_at` hidden, under 25%
    (dev, seed 0; the crate passes on five).
    `critic::master_rejects::lemma_early_done_rejects` too: 7.05M on seed 2 of the whole crate, under 13% with that lemma over any `s: Seq<Fr>` (`lemma_done_complete`; dev, seed 0).
79. **After specs grow, run the whole crate: a lemma you never touched can run out.** `shell::heard_fold::lemma_keys_app` (two calls, one unfolding of `keys_of`) went over 12M once `master.rs` gained three
    clauses; `dev.sh` of the changed modules had not shown it. `spinoff_prover` alone did not help. Hiding the key derivations did (dev, seed 0): `rfc_next_keys` 97%, `rfc_packet_keys` 40%, both 50%, both and the two
    `nth_secret`s 18%.
80. **A `broadcast use` left at the top of a fn that no longer needs it.** `quic::Connection::poll_transmit_body_b` 7.20M to 4.53M (seed 2; 4.35M to 4.53M on five) by deleting `broadcast use group_ld_grew`:
    try that before a split. And a step relation that gains clauses (`transmit_step`) is opened in a lemma of its own: `shell::shut::lemma_one_sent` 99% to under 15% of the cap (dev, seed 0).
81. **Every fact cheap alone, dear together: name both contracts and prove the implication outside.** When: trial copies show 1% for each conclusion and over 100% for all, and more `hide`s make it worse. Move: the
    callee's whole ensures as one open spec (`close_step`), the fn's own as another (`closing_polled`), a proof lemma from the one to the other, and `hide` of the fn's own in the exec body.
    `quic::conn::tx_build::poll_closing_b` 95% to 126% before, under 1% after; the lemma 60% to 69% (dev, seed 0).
82. **A branch in a long exec fn is a case split over its whole context.** `if now > self.now { .. }` went to a fn of its own (`closing_clock`).
83. **To find the dear call, cut trial copies after each call**: `assert(goal); assume(false);` in dev only, the tree restored after.
84. **A witness that needs a derived key costs a budget once `rfc_initial_keys` unfolds**: choose one that needs none.
85. **A new opaque conjunct of an invariant reaches the witnesses through one lemma**: a `forall|v| .. ==> #[trigger] pred(v)` ensures on the base witness lemma serves every caller that builds by record update.
86. **An exec fn that ends in a long proof block: the block in a lemma over `v0`, `v1`.** `quictls::qsg::QuicServerG::ev_send` 92% in quick.sh, 87% in dev, 52% after, the lemma (`lemma_ev_sent`) under 25% (dev,
    seed 0). Its `requires` are the called fn's ensures, copied; say also what the first half used and dropped (there `v_live`).
87. **`hide` of a spec that the body never reaches crashes Verus** ("use of undeclared variable fuel%"), in quick.sh alone: dev.sh passes. After you move a proof out, look at the `hide`s left behind in every fn of the file.
88. **A satisfiability witness over the line: its states in one lemma, what holds of them in others.** `quictls::api::sat_qs_receive` 7,133,160 on seed 1; `hide`s in its body made it fail (over 150%), as did calling the helper lemmas beside the states' `let`s; with `sat_qs_receive_states` (shapes in the ensures), `_mid` and `_ends`, 29% (dev). A `hide` that makes a fn dearer says the split is in the wrong place. Seeds other than 0 were not measured when this was written.
89. **A lemma that only packs given relations into one opaque relation, over the line though each clause alone is cheap.** `quictls::qsg::receive::lemma_rx_post` went from 2,416,354 to over 150% when a definition elsewhere was renamed and split; `hide`s, a case split and one lemma for all the facts each still ran out. What held: one small lemma per given step (`lemma_rx_step_facts`, `_tls_glue`, `_tls_fed`, `_refed_open`, `_refed_end`), each with the other relations hidden, and a last one that calls them and reveals the goal only: all under 42% in dev, not among the crate's eight dearest in quick.sh. To find it: a probe lemma per clause, all in one dev run.
90. **A stronger conjunct for an existing relation makes old lemmas false: give it a relation of its own.** `keyed_same` inside `pns_same` needed a premise on `lemma_kept_pns`; as `pns_keyed` (`pns_same && keyed_same`), used where the keys matter, the old lemma holds as it read. The same for a frame: the fact a lemma misses goes into the frame (`tx_frame`: no send brings back a connection that ended), not into the lemma's premises.
91. **Five seeds of one lemma in seconds.** When: a fn is `spinoff_prover` and passes on seed 0, or fails only in `scripts/rlimit-seeds.sh`. Move: log its SMT text (move 15), then for each seed put `(set-option :smt.random_seed N)` before it and give it to the pinned `z3 -smt2 -in`; the first and last `:rlimit-count` differ by the fn's cost. `shell::critic::alert::lemma_sent_parts` (3.6M on seed 0, over 12M on 2 and 4) was settled so in minutes, where the crate's seeds take an hour: its `reveal(fits)` went into a lemma of its own (move 14), and packet_parts, alert_sizes and nothing_out got a solver of their own; all pass on every seed. To see what a query pays for, drop one `(assert ..)` after the last `(push)` at a time: if only the fuel axiom matters, no premise is to blame.

92. **A lemma that must use one more big relation: take what it gives as a `requires`, and call the other lemma in the parent.** `shell::lifted::lemma_lift_first` ran out (150%) when it called
    `once::lemma_lift_once`, which needs `run_ok` beside `server_ok_run` (a second `hide`); with `!sent_by_life(ls, at) ==> retry_once(h, ls, at)` as its premise and the call in
    `lemma_accounts_proved` it is not among the dear ones (dev, seed 0).
93. **"Verus does not recognize this trait bound" on a tuple: take the type as a parameter.** Verus takes `(u64, u64): Clone`, and refuses `T::S: Clone` where `T::S` is that tuple, be it a bound of the
    trait's associated type or of a fn. Move: `fn new<S: Clone>(c: usize) -> CapVec<T> where T: Elem<S = S>`; callers infer `S` (`byteq::capvec`). A newtype around the tuple works too, but
    `ctmir` does not read an index into a `Vec` of it, and two fns of quic lost their `cost-rel` line. `cargo check` and a dev run of the generic crate pass either way: check a crate that calls it.
94. **A quantity that must not rise: carry the comparison, not the sum.** When: a second resource (bytes) goes along with the budget through hundreds of fns. Move: one closed `owed(b, z)` (`asked + z * left`)
    and one clause `owed(final, z) <= owed(old, z)`; calls and loops chain by transitivity, and only a fn that allocates meets a product (`Budget::ask_slots`). The clause on all of h3's budgeted fns moved
    no fn over 71% of the cap (dev.sh, seed 0). Pitfall: it proves at once in a fn that forgot its report, so it needs `scripts/ask-sites.sh`.
95. **A fn whose call costs though nothing is left to prove: its own `requires` out of sight.** When: `assume(false)` before a call shows 0.4% of the cap and right after it 46%, no clause of the
    callee's `ensures` and no `hide` makes a difference. Move: the call and what follows go to an inner fn with the same `ensures`, whose `requires` are the callee's and one `#[verifier::opaque]`
    bundle of the outer fn's; each closing lemma gets a wrapper that reveals the bundle. The inner fn then needs no `hide`. `quic::Connection::add_built_b` 69% to 7%, wrappers 45% and 37% (dev, seed 0;
    103% on seed 3 before).

84. **A lemma called for its numbers, where no number is needed.** `quic::Connection::collect_frames_b` ran out (150%) with `lemma_sized()` (16 sizes of types) at its top, and is under 64% without it: its
    clause adds up constants and its callee's clause. Call such a lemma only in the fn that meets a `slot_bytes` or `node_bytes`, and in a loop's body again: a loop does not see what was proved before it
    (dev, seed 0).
85. **A cost per element of a list that the fn returns.** `asked <= old + K * (out.len() - old(out).len())` chains through calls and loops as linear arithmetic, and the cap on the list's length closes it once,
    at the top. What a round asks though it adds nothing goes in a constant beside it: `invariant_except_break` without it, the loop's `ensures` with it (`streams::poll::poll_ctls_b`, `poll_lap_b`).
86. **What a clause about bytes forgets first**: a scratch buffer made to measure something, asked even when nothing is sent; and a push, whose list doubles (`n` pushes ask for under `4 n` slots, not `n`).
87. **A second sum beside a fn's cost: behind one opaque predicate, with a lemma for the step.** `h3::request::run_b` 135% to 53% and `RequestStream::on_data_b` 138% to 86% (dev, seed 0): the invariant
    `asked + held + credit <= old + K * done` became an opaque `asks(a0, a1, have, got)`, `on_data_b`'s own form of it a second opaque fn, and each step one lemma that reveals both. The arguments are plain
    numbers, so the lemma sees none of the machine. Write `K` as a literal: behind a `spec fn` (`m_line()`) the same products were nonlinear, and `advance_buf_b` failed with it.
88. **A trait's clause that no implementation can prove yet.** `sized() && Self::capped() ==> ..` with `spec fn capped() -> bool` on the trait, `false` in the implementation: the generic callers are proved now, and
    the day the implementation can, one line changes. Until then the clause says nothing of the shipped type: say so in an open row. (`ConnApi::capped`, `H3ServerApi::capped`.)
89. **A machine that grows by what it is fed: `asked + old(self).bytes() <= old(asked) + final(self).bytes()`.** `bytes()` counts what the state has asked for so far. It chains through calls with no term for the
    input, and the bound on `bytes()` closes it once, at the API (`h3::qpack::section_dec`, `h3::req_stream`).
90. **Reports stand in the block of the step** (`Budget::ask`). A struct literal's braces are a block: move the fields that allocate into `let`s before it (`accept_body`). One `ask` a step, or scripts/ask-sites.sh names it.
    A fn that returns its cost and ticks nothing must not take the `Budget`, even to report bytes: ct-check calls each fn that takes it a cost
    root and wants its steps ticked inside ("unpaid", at most three). Leave it quiet; the caller that ticks its cost reports its buffers. Each other
    fn that newly takes the `Budget` needs a line in tools/ct-driver/expected-budget.txt: run ct-check once before the handover, not at the merge.
91. **Find what costs before hiding.** `on_gated_one_b` was at 100% and up; seven sets of `hide` made it fail or run to 150% and more. Cutting the body at one point after another (`assume(false)` in a scratch copy, 8 s each, never committed) showed that the branch that closes was 60% of it; three lemma calls of that branch went into one lemma (`lemma_one_shut`): 105% to 73% (dev, seed 0; other seeds not measured).
92. **`lemma_wf` for one bound brings every invariant.** When: a fn that only adds up costs runs out as soon as one more sum is stated. Its `q.lemma_wf()` was there for `mem_len() <= mem_qs()` and gave some
    fifteen invariants of the connection besides. Move: a lemma that ensures the one fact and calls `lemma_wf` in its own body (`shell::units_g::tail::lemma_qs_mem`): `tail_reply` 150% to 12%, `tail` 150% to
    20%, no `hide` left (dev, seed 0). Nine sets of `hide`, an early assert (24% alone, 150% in the module) and a lemma for the chain did not help.
93. **A number for a type's size, with nothing trusted.** When: a cap must be a numeral and `size_of` has none in Verus (a `global size_of` is an axiom). Move: a closed `sized()` that says `size_of::<T>() <= k` for
    each type, a `lemma_sized` that opens it, and beside it a rustc `const _: () = assert!(size_of::<T>() <= k);` for each conjunct; clauses read `sized() ==> asked <= old + m(n)`, and the theorem names
    `sized()` as a hypothesis (`*/api_spec/mem_ask.rs`). Values of the caps: one lemma by `(compute_only)`; a sum with a variable count needs its products as a separate `nonlinear_arith` step.
94. **A tree fn that moves a node out of its box makes a new box.** `let Node { .. } = *b` and `Box::new(Node { .. })` on every level is a buffer a step, and a clause "at most `z` bytes a unit" does not notice.
    Move: pass `n: Box<Node<V>>` down and write its fields (`relink(l, n, r)` in `byteq::avl`), so that a rotation asks for nothing and `asked <= old + one node` holds for the whole insert. For the
    clause over every `z` where nothing is asked: `lemma_owed_up(*old(bud), *bud, 0, 0)` at each return. `join_n` 58% of the cap, `split` 66% (dev, seed 0).

96. **A lemma that only passes a chain on: one lemma for each fact carried.** `quictls::qs_drops::lemma_after_pass` (the log only grew, and nothing reopened, over five states) ran out (150%) with
    `log_by` and `conn_rx_run` revealed at its end; one lemma for the log and one for the phase, each reveal in a lemma of its own over two states, 8% and 9% (dev, seed 0).
97. **Which hide, again (moves 14, 24).** `quictls::receive::lemma_rx_post` 117% with `hide(qsg_core_ok)`, 80% with none, 54% with `hide(qs_ensures_feed)` alone, 149% with `kp_ok`; `quic::lemma_read_done` from
    7.0M in the whole crate to 72% in dev without its one hide (seed 0). None of them had changed: the specs around them had grown.
98. **An entry fn whose exits each prove a long contract: one exit fn for all that end early.** `quic::Connection::poll_transmit_body_b` 7.57M (seed 3): each of four returns cost about a third. One fn for a connection that is not open
    (`poll_shut_b`, which ensures the contract's bundle) took it from 92% to 41% (dev, seed 3); asserts before each return had gained 10%. In `collect_frames_b` the two lemma calls that only the early return reads went
    into its arm: 89% to 72% (seed 2). Lemma calls nothing reads: `sat::lemma_sat_open_released` had four, 81% to under 50% without them (seed 3).
99. **No tuple `let` over a quantifier whose trigger names a part of it.** When: an opaque spec says `let (s, w) = (.., waiting(..)); forall|n| .. #[trigger] w[n]`, and after `reveal` even a lemma that restates that very conjunct
    fails ("postcondition not satisfied", cheap). The pattern keeps the projection of the tuple and never matches. Move: one `let` for each. `shell::decided::agrees`: `lemma_waits` failed at 1% of the cap, passes with two `let`s.
100. **New acts that no fold reads: a second list of lives, and one blindness lemma for each clause.** When: the lives need acts (recovery's) that no clause proved so far reads, and forty inductions go over the lives. Move: leave the lives;
    a second fold puts the acts in (`shell::woven::whole`), `strip` takes them out again, and `blind.rs` proves each conjunct from the stripped equality. No old induction changed; the dearest new lemma 31% (dev, seed 0).
101. **A middle state chosen, then handed on.** When: a lemma opens a step with five middle states and goes on to use them. Move: choose them in one lemma, pass them to a second as arguments: 8.35M to 2.83M and 7.0M to 1.6M (`quictls::qsg::rans`, seed 0).
102. **Hide the constant's bytes, and look at five seeds of each variant.** When: a lemma over `frame_ok` passes on most seeds and runs out on one or two. `shell::critic::get::sends::lemma_control_frame`: 0.7M on seed 0,
    12M on seeds 2 and 4 in the whole crate. `spinoff_prover` alone left 11% on four seeds and 52% on one; `hide(ctrl_preamble)` with it 9.5% on all five; `hide` of `their_tp` or `all_through` made it 38% to 48% on all,
    and a lemma of its own for the flow-control part 9% to 49% (dev, five seeds).
103. **After you generate a quic spec again, check the crates above it.** `v_dgram_took` read the clock where it had called a view of it, quic stayed green, and `quictls::qsg::logrx` failed on all five seeds for one missing
    `lemma_unfold_v_now_spec`. Run `scripts/dev.sh` on the users of every definition whose text the generator changed, in quictls and shell too.
- **Several failures in one module under one seed, one of them cheap: it is the module's shared process.** `critic::alert`: seed 4 of the whole crate failed four lemmas after a merge, `lemma_nothing_out` with "assertion failed" at 0.45M and three at
  12M, while seeds 0 to 3 passed. `spinoff_prover` on the four: under 65% of the cap on five seeds (dev). Not measured: whether one of them alone would have done.

81. **Near the cap, first delete every `hide` and measure (again moves 14, 24, 46).** `shell::ends_on::lemma_end_log` went 97% to 116% with more hides, and under 3% with none and two small lemmas split off: each `hide` adds a quantified axiom.

82. **Do not reveal an opaque bundle beside a big `match`.** `critic::debt::lemma_due_*` took `free` (opaque, four conjuncts), revealed it and unfolded `debt`: 8M to 11M each. With the conjuncts themselves as `requires` and an empty body: under 1M.
    The caller opens the bundle once, with the `match` hidden.
83. **Glue without its context.** When: a caller only collects conjuncts that lemmas give it, and its own `requires` is a big bundle (`sat::lemma_sat_open_released`, 7.5M on one seed). Hiding each conjunct still cost 6.4M. Move: a lemma over
    the two states alone that takes the conjuncts and gives the whole (`lemma_release_is`): the caller fell to 0.3M. To find the dear conjunct, prove each in a lemma of its own once and read dev.sh.

69. **An opaque `forall` whose body binds a tuple `let` may have a trigger that never fires.** Move: write the terms out, or name the body as a predicate and trigger on that. In the same clauses: `x matches Some(d) && p(d) ==> q(d)`
    loses `d` on the right; write `x matches Some(d) ==> (p(d) ==> q(d))`.
70. **One step of an induction over the run, in a lemma without the run (move 66 again).** `shell::named::lemma_later` 117% of the cap to 22%, `lemma_gone_later` 133% to 150% before (dev, seed 0).
71. **A case lemma over many arms: one lemma an arm, each with its own narrow `requires`, and a name for each disjunct of the clause.** `shell::begun::lemma_begun_taken` 150% to 54%; the names (`master::client_met`, `crowded`, `unlucky_turn`) leave
    an opaque clause with few arms. Exactly one hide can be right: `critic::begun::lemma_unopened_rejects` 143% with none, 4% with `hide(opens_conn)`, out again with two (dev, seed 0).
72. **A fact about a flag over a log: a parameter on an opaque conjunct of the invariant there is.** `quic` `wf_written(.., done)` in place of a new conjunct that every op would have to restate.
73. **"What is left out" of a walk: say it from an offset, by induction backwards.** `quic::api_spec::opened::walk_whole` says of each offset the walk comes to that a packet opens there and is in the list, or lies behind the stop. Opaque in the caller's
    conjunction from the start: open, `quictls::qs_drops::lemma_drops_seen` ran out and `lemma_mid_drops` did not end in 7 minutes; opaque, 3%.
74. **A lemma at 60% in dev can be over the hard cap in the whole crate.** `shell::answers::lemma_reset_owed`: ok in dev, 11.2M in quick.sh. Cut in "the unit" (needs the run) and "the clause" (no run): 15%.
75. **A filter's exit code is not the tool's.** `dev.sh .. | grep .. && git commit` committed three failing lemmas. Read dev.sh's own `ok`/`FAILED` line.
81. **An exec fn's error arm in an exec fn of its own, over the old states as ghosts.** When: probes (move 29) show an arm that ends in one more call dear, and scoping its lemma calls or
    merging the returns only moves the cost between seeds. Move: the last call and its proofs go to a fn whose requires are the state before against the fn's start. `quic::Connection::on_gated_one_b`
    70% to 105% over five seeds, 32% to 40% with `close_refused` (5%) (dev). Four variants of the first kind stayed at 62% to 86%.
82. **One seed's dev run hides a dear lemma; the spec behind the fact decides which `hide` pays.** `shell::critic::master_rejects::lemma_keys_of_an_earlier_turn_rejects` 118% on seed 2: `hide(taken_ok)` left 86% to
    100%, `hide(discarded)` 4% on all five, both 17%.

104. **One `forall`, one kind of fact.** When: a push lemma over "each offset is in bounds and a packet opens there" fails with "postcondition not satisfied" or runs out, though each half is plain. Move: two `forall`s, the bound
    triggered on `offs[i]`, the opening on `ps[i]`, and `hide` of the opening's spec in the push lemma. `quic::api_spec::walk_order::lemma_placed_more` 127% to under 17% (dev, seed 0).
83. **An exec fn that adds up what two callees cost: hand the callee's part over closed, and add in the lemma alone.** `shell::server::second_half` 150% after a merge. A lemma for the closing proof with the sums as its `requires` left
    98% to 107%, the budgets before and after each callee as plain arguments 100% to 107%; the five facts about the rest as one opaque spec that `work_rest` ensures (`rest_two`) 76% to 90%, and the idle arm's return in a lemma 45% to 47%.
84. **A lemma that gathers facts of the run and then says one thing of each slot: the slots in a lemma of one view.** `shell::timely::lemma_opens_fine` 46% on seeds 0 to 2, 108% on 3 and 4 (dev), 4% on all five with `lemma_slots_fine`.
85. **After a merge, "resource limit" on a tiny lemma: a side's clause got stronger (move 39 again).** `used::lemma_no_read_due` ran out because one branch excused "reset" and the other only "reset and cut off". The code did the stronger thing
    already; the exemption had to be sharpened at the bottom (`part_took`) and in each statement above it.

## From cl-recvfix
- **Several exec calls in a row whose ensures only chain: a fn with the chained contract (move 33).** `quic::Connection::on_cid_frame` was 8.07M in the whole crate after a merge. A lemma for its closing verdict made it dearer (72% to 84%); its two path calls and
  their transitivity lemma in `settle_stale` left 53% on five seeds (dev; the merge took the other cut of it, `on_new_cid_frame`). Find the place first (move 29): the cost rose after the second call, not at the verdict.
- **A walk that must go on past an error: one total step fn.** `quic::protect::walk_step(b, r)` gives for Ok and for Err a packet or none, a length and an error or none. Every walk over the datagram then has one recursion, and the inductions kept their shape
  (`open_from`, `walk_whole`, `got_run`), where a branch for the error arm had asked for a second case in each.
- **A lemma over offsets of a walk: one lemma for each side.** `quictls::qs_where::lemma_in_front` 150% with `opened_at` and `placed` revealed; in `lemma_offs_before` and `lemma_short_behind` not among the dear ones (dev, seed 0).
- **A `reveal` of the step relation at the top of an exec fn is paid by every call (moves 64, 66).** `quic::H3ServerG::refeed_kp` 101% to 121% over seeds 0 to 2 (dev; 8.36M in the whole crate): the `reveal` at the two exits only, 45% to 75%;
  the long exit's in a lemma over the states before and after (`lemma_refeed_opened`), 15% to 19% on five seeds.
- **After a merge, `cargo build` or `cargo check` is no check of ghost imports:** they go under `verus_keep_ghost`. ct-check's dump build does see them (`shell::over_why`, an import whose lemma had moved). Run it, or `dev.sh` on every file that names what moved.
- **A critic lemma from `act_ok` to one arm, with an empty body (move 78).** `shell::critic::fixed::lemma_early_drop_rejects` 89% to 134% over seeds 0 to 2 (dev); "`act_ok` of the act is `gone_ok`" with `hide(gone_ok)`, "`gone_ok` is the clause", and a parent
  with `hide(act_ok)`: each under 10%. A premise too many (`!no_path`) had changed nothing: the lemma was true, only dear.
- **An invariant that gains a conjunct true only between calls:** name the rest (`quictls::qsg::inv::qsg_held`, `qsg_inv` without `h3_on`), and let the lemmas that do not read the new conjunct ask for that; the state in the middle of a call still has it.
- **Five green seeds in dev are not five in the whole crate.** `shell::packets_left::lemma_packet_heard` 26% to 30% on five seeds in dev, over 12M on seed 1 in the whole crate (its opaque `heard_out` opened beside a `choose` and the lists of lives; cut in
  four, none of them among the dear ones). In two minutes a seed: quick.sh's command line with `--smt-option smt.random_seed=N --verify-only-module MOD`, which has the whole crate's context. Do it for each new module before the seed run.
- **A name through a glob: grep `fn NAME` in all crates before you name a spec.** `walked`, `packet_len`, `turn_end` each cost a run (E0659).

105. **When every `hide` is chaos, make the arm's spec opaque.** `shell::critic::debt::lemma_due_stream` (one arm of `master::debt`) stood at 4.1M to 7.5M over the seeds; twenty-five sets of `hide`s gave 50% to 150%, and `hide(owes_stream)` with
    `hide(tls)` ran out though each alone passed. `#[verifier::opaque]` on `owes_stream`, revealed in the one lemma that reads it: 5% on all five seeds (dev). And a `forall` over keys (`sealed::lemma_keys_life`, 4.0M to 7.8M) needed
    only `hide(tls)`: the recursion was already said equal by the lemma called.

106. **Try every `hide` on five seeds in a minute, on the crate's own query.** `dev.sh` said 18% for `critic::debt::lemma_reply_due` alone, 120% beside other modules, and the crate 10.8M. Move: quick.sh's Verus command for the one fn with
    `--log smt --log-dir D`; in the `.smt2` swap the name in `(= id fuel%..)` of the `_nondefault_fuel_definition` axiom and the `random_seed` of its head, and give each text to the pinned `z3 -smt2 -in` (first against last `:rlimit-count`).
    There: `owed_reply` 74% to 136%, `tls` 51% to 59%, `ending` 45% to 53%, and every pair of names out of budget on every seed. So look for the one name; do not add a second.

107. **A lemma about a packet's bytes unfolds its AEAD tag.** `shell::critic::caused::lemma_retry_gives` (a Retry gives one ID) 3.4M on seed 0 and out on seed 1 after an edit elsewhere; `hide(crypto::gcm::spec_gcm_seal)` with `spinoff_prover`:
    under 0.3M on five seeds.

## Measure
- `scripts/quick.sh CRATE/MOD/FN` while proving; `scripts/rlimit-seeds.sh CRATE 5` for all five seeds of a crate; `scripts/prepush.sh CRATE..` before offering a merge.
- Under 5M on every seed is comfortable. 5M to 8M passes but will drift after the next merge, so split it. At or over 8M on any seed is a failure.
- The first fn of a module's shared process pays for its context (4M to 5M in quic); `spinoff_prover` often drops that, not always.
- `rlimit-seeds: near:` lines name what a merge may push over: split those before offering.
- One fn under seed N, in a minute and with the count of the seed gate: quick.sh's own command line with `--smt-option smt.random_seed=N --verify-only-module M --verify-function F` (a glob: `'*spaces_b'`).
- What `dev.sh` lists as NOT RECHECKED it means: a witness built on `RecvPns::new` (`api::conn::sat_ConnApi_open`) failed on every seed, an hour into the seed gate. Run those users before it. A failed seed 0
  also makes every other seed a whole Verus run.
- Always measure the parent and every new helper. A split that moves cost into a helper only relocates it.
- `dev.sh`'s share of the limit is too low for a fn whose crate has many fuel ids: `critic::busy::lemma_pings_are_no_progress_rejects` was 55% there and 118% in quick.sh. Many modules in one dev run err the other way.
- Check the exit code, never the output tail.
- `scripts/dev.sh` says which users of a changed contract it did not recheck; read that line. An `ensures` threaded through a crate also needs the trait impl's `lemma_wf` (`quictls/qsg`), and a lemma another module calls. A fn whose contract did not change can still cross the cap when its module's specs grow (`ping_start`: 131% to 76% with `spinoff_prover`).
- A module run alone takes 3 to 4.4 GB (quic, quictls, shell): three at once on 16 GB, no more.
- A Verus run sees `#[cfg(verus_keep_ghost)]` items always: an import that lacks it fails in the plain build only. Run `cargo build` too.
- One quick.sh at a time in a tree: a second one overwrites the first's result file, and both then read as failed. And no edit while it runs: it reads the sources again for its later builds.

- A seed run can fail with no Verus error: a fn between 8M and the hard limit verifies and is still over the cap. The gate's tail may cut the names off; `python3 -I tools/rlseeds.py <crate> --pin tools/verus-pin.txt --ceilings tools/rlimit-ceilings.txt target/rlimit-seeds/<crate>/seed-{0,1,2,3,4}.json` prints them, and the first seeds' files can be read while the rest still run.

`dev.sh` ends with "NOT RECHECKED: the users of changed ..". After a change to an opaque relation or an invariant (`keyed`, `conn_fresh`), run each module that names it: two proofs of quictls stayed broken for three commits because
only the modules edited were run. A `quick.sh` in the background is read by its last lines, not by the exit code of the command around it.
A satisfiability lemma without `#[verifier::spinoff_prover]` can cost half again as much in the whole-crate run as in `dev.sh`.

**A lemma that takes an opaque relation apart to hand on its parts: state the parts as one conjunct of it.** `quictls::qsg::receive::lemma_rx_half` revealed `rx_step_post` and rebuilt `rx_half` from the same clauses: 10.4M in the
whole crate, and hides and splits made it 11M to 12M (each adds the fuel axiom, move 24). With `rx_half(..)` itself in `rx_step_post`, proved once by `rx_step`, which had room, it left the list of the dearest four (dev, under 30%).

- A lemma for one arm of a big `match` spec (`master::frame_ok`, STREAM): one lemma opens the spec and takes each conjunct of the arm as a
  `requires`, with no `hide` (25 hides: over 12M; none: under 0.4M), another proves the hard conjunct over plain variables, and the caller
  keeps the spec folded with one `hide`. `critic::get::sends::lemma_stream_arm`; `lemma_control_frame` over 12M on four seeds, 3.4M after.

- **Quick.sh green, no line near the cap, and one seed runs out: a satisfiability lemma that joins open specs.** `quictls::api::sat_qs_rx_kp` 0.07M on seeds 0 and 1, 8.2M, 11.9M and over 12M on 2 to 4: three lemma calls and two `reveal`s
  in one body, with `pipe_receive_rx` open. The bound in a lemma of its own, the step in another, and that one spec hidden in the parent: none reported on five seeds (dev). `quick.sh` said nothing of it; five seeds of `CRATE/api` in dev take three minutes.

## Adding to this file
Found a move that worked and is not here, or a pitfall in one that is? Add it: when it applies, the move, one example with its fn, commit and
rlimit before and after. Say what you did not measure.

**A relation over whole servers: say it of one connection, opaque, and take every `hide` out.** When: lemmas that only pass facts on (`unit_ok`,
`world_ok`, `conns_on`, `heard_ok`) run out with five to nine `hide`s, and splitting them makes new ones run out. Move: delete all the
hides; bundle what is passed on in opaque predicates (`stepped`, `worlds_on`), and state the step for one slot's two views `p`, `q`
(`went_on(p, q)`, `stood_still(p, q)`) with no `SpecServer` in it. `shell::h3_run`: four lemmas over 150% and two over 125% to none
above 20%, the module from 167 s to 25 s (dev, seed 0).

**One step of one connection as an opaque fact, and one lemma that gives it.** When: an induction over the run whose cases each reveal the step fn, the invariant and the account. Move: an opaque `known(h, cfg, l, q)` (a view and its
life) and an opaque `step_known(old, u, new, w, g)`, both ensured by one lemma over the run; the clause's own lemmas reveal those two alone. `shell::owed`: three lemmas from 150% to under 50% (dev, seed 0); the next
clauses, `shell::sourced` and `shell::spoken`, took them as they are and stayed under 20% and 36%. Not measured: the other seeds.

**A clause under a `match` over acts: a lemma for one act of one kind.** `shell::spoken::lemma_lift_given` 150% with two `hide`s and a `forall` over all kinds; with the act's kind in a helper's requires (`lemma_given_at`), none
above 15% (dev, seed 0).

**An induction over the run: the step in a lemma over two views, not over the run.** `shell::sourced::lemma_sourced_upto` passed on seeds 0, 1 and 4 (under 20% in dev) and ran out on seed 2 in the whole crate, with the step's two
`forall`s in the induction's own body. The induction, the step at index `i` with `hide(server_ok_run)`, and the step over `old`, `new` in three lemmas: none above 11% on seeds 2 and 3 (dev). Try the seeds of a new module this way before
the long run.

**Why many `hide`s make a lemma dearer, not cheaper.** One `hide` in a body turns the crate's fuel axiom into a `forall` over every fuel id with a case for each hidden name. `shell::home_used::lemma_unit_ran` with six
`hide`s ran out (150%): 135,000 of its 141,000 instantiations were `nondefault_fuel`. With `hide(server_ok_run)` alone, and the relations it hands on made `#[verifier::opaque]`, the four lemmas that ran out are under 34%
(dev, seed 0). So: one `hide` at most, of a spec that cannot be opaque; for the rest opaque specs and a local `reveal`. To see it, run with `--log smt --log-dir D` (dev.py's list of flags) and
`z3 smt.qi.profile=true FILE.smt2`, and add up `quantifier_instances` by name; `--profile` lists user quantifiers only, and shows a few hundred here.
**A nested layer step (`transmit_step`, `qs_tx_kp`, `h3s_step_transmit`): one lemma a layer.** Each unfolds its own relation and hands the inner views on as arguments. `quictls::qsg::went::lemma_went_spent` 150% in one body.
**A new conjunct in a step relation of quic needs its witness.** `conn_vocab::sat` builds an open connection; `dev.sh` lists it as NOT RECHECKED. Run `scripts/quick.sh quic/api_spec::conn_vocab::sat` at once; for a conjunct of
`master::recovery_proved` or `accounts_proved`: `shell/critic::{get::whole, alert, hello, goodbye, decided}` and `shell/story`.

Measured on small lemmas too: `shell::gone_waited::lemma_waited_here`, three lines, 150% with `hide` of three specs (two of them recursive), 1.5% with none; `lemma_slot_waited` and `lemma_timed_waited` of the same file
150% with seven and nine, 9% with none and with `hide(server_ok_run)` alone (dev, seed 0). Write a new lemma without any, and only then try one.

**A body whose cost jumps at any edit: split the exec code, do not `hide`.** When: one more linear clause in a callee's ensures (a byte clause) takes a fn from 57% to over 150%, and each set of `hide`s gives another number, most of
them worse. Move: first take the new clause out of the fn alone; if it still fails, the arithmetic is not the cause. Then move the exec choice into a fn of its own that returns the decision (`Option<Level>`), and each arm's proof
into one lemma over views, so the fn is a `match` of a call and a lemma. `quictls::qsg::pump::pump_crypto` 57% before the clause, 133.5% with it, 51% to 150% under nine sets of hides, 27% as `pump_next` + `lemma_pump_idle` +
`lemma_pump_fed`, the same with and without a `hide` (dev, seed 0). In `receive` the hides were the harm: 57% without them, 150% with.

**A cap's number: let Verus compute it.** A script that evaluated the `mem_ask` files took another crate's `m_tail` and gave a `TURN_MEM` 29 MB too low, which went into a commit. Check that the script gives the old number on the old
tree, and run `lemma_turn_mem` before the number is written anywhere.

**A counter's clause in a heavy fn: an opaque relation and one lemma a step.** When: `final(bud).asked() + final(self).x() <= old(bud).asked() + old(self).x() + k * load(p)` is added to a fn that walks packets or frames. Move:
name the line (`Connection::asks_rx(o, a0, c, a1, x)`, opaque), state it in the callee, the caller and the loop, and step it by lemmas that alone reveal it (`lemma_asks_then`, `lemma_asks_packet`). `on_counted_pkts_b`: 44% with no clause, 105%
with the plain line, 52% so (dev, seed 0). `hide` of the two spec fns in the line made it worse: 159%.

**A recursive spec hidden in the fn must be hidden in the lemma split from it too.** `Reassembly::insert_b` 150%; its closing proof moved to a lemma was 150% as well, until `rfc_received`, `rfc_contiguous`, `from` and `put` were hidden there: 16%.

**A raised bound goes up to every caller in the same step.** dev.sh takes the callers' word: a callee given 64 bytes more proved, and its caller, not a target, was pushed unproved. dev.sh prints the users it did not recheck; make them targets.
**A long exec fn over the limit: find the costly stretch first, then move a callee's whole premise into a lemma.** When: a fn of calls and
glue lemmas is near the cap on some seeds. Find the stretch by putting `assume(false);` at one point after another in a dev.sh run (take it
out again: textgate refuses it); the step between two points is what the stretch costs. If it is the premises of the next call, state that premise as the lemma's ensures over
`self` before and after, with each changed field as an equation. `UnitsG::pump_unit` (`finish`'s `holed`): 90% to 55%, all five seeds;
`UnitsG::reset`: 89% to 65%. Wrapping the same proof in `assert(..) by` made `pump_unit` worse (94%), and so did moving only the end's lemmas into one (90%).

**`hide` of what a fn only passes on, tried in groups.** `shell::server::halves` ranged from 72% to 124% over the seeds; with cost and history
definitions hidden (`x_turn`, `m_timer`, `units_inv`, `turn_events_ok`, ..) 61% to 63% on all five. One group alone made it worse (145%), so
measure each on seeds 0, 2 and 4. In `part_work` every such hide ran out.

**Bundle what an exec fn only hands from its callee to its last lemma.** `shell::server::halves` stood at 98% to 108%; more `hide`s, one closing lemma and asserting the callee's requires one by one all made it worse (up to 130%). To find
where the cost is, cut the body with a temporary `assume(false)` (on a kept copy of the file) before and after each call: here it was all in assuming the second call's ensures. Six ensures of each callee went into one opaque spec fn
(`half_one`, `half_two`), revealed only in the callee and in the closing lemma: 38%. The same move on `second_half`'s own callee did nothing: measure each.

**A matching loop between two clauses of one relation.** `forall|k| p(ts[k], #[trigger] at[k])` beside `forall|k| q(at[k], at[k + 1], #[trigger] ts[k])` runs for ever: each term makes the other's trigger, one step on. Give both the same
trigger (`ts[k]`): `fair::lemma_woven_longer` went from out of budget to 5%.

**`hide`: measure, do not guess.** A `hide` of a spec that the body only passes on (a callee's ensures that is a lemma's requires) can halve a fn: `QuicServerG::refeed` 87% to 55% with `hide(qs_ensures_feed)`. Two more beside it
(`h3s_step_refeed_kp`, `kp_step`) ran it out. So try each alone, then sets, with a script that puts the line in, runs dev.sh and reads the figure. In a critic lemma over `sent_allowed` or `act_ok`, five `hide`s ran out (150%) and none
at all passed under 5%. What did help there: `hide` of a spec needed only as an atom (`discarded`: 90% to 42%).

**Conclusions in one opaque predicate, and no requires that is not read.** A lemma with ten ensures handed to a body that needs two is dear at the call. Put them under one opaque name (`refed_ends`), reveal it where one is needed. Reveal
a big step relation in a small spinoff lemma that gives the one fact, not in the induction.

**A second kept fact beside a first: a Boolean parameter.** `why_so(b, ..)` with `b` for "closing" or "any end" let every lemma of `why_known` carry `reasoned` too, for no new proof.

**A lemma about a packet under derived keys: say it of any key pair.** When: `rfc_initial_keys(id)` stands in a lemma whose proof does not care which key it is; Z3 opens the derivation (HKDF, SHA-256). Move: an opaque
datagram over a free `k: SpecKeyPair`, the lemmas over it, and the derived key only in the last one, under `hide(rfc_initial_keys)`. `shell::critic::get::token`: `lemma_second_opens` 131% (split alone: 150% and 114%), all under 26% after
(dev, seed 0).

**A witness run with one more ending: acts that move no fold.** When: a run written out by number (`critic/get/run.rs`) needs a longer end. Move: a predicate for "the longer list is the shorter one and then acts of these quiet kinds", one
recursion per fold over it, and the old lemmas at the old index. One predicate for each question the old flag answered (`closes`, `lossy`, `ends`), not a new `&&` at every use. `critic/get/lost.rs`: W3 by 55 lemmas, no second run.

**A property of every packet of a run: per packet, then an induction over any list.** `shell::critic::get::state::lemma_sent_no_close` (no datagram sent holds a close) took 1.0M on seed 0 and ran out on seeds 1 and 2 in the whole crate: it
unfolded sixteen acts, their packets and `frames_of` in one query. Now `mute(p)` for one packet, `lemma_mute` over any list, and the run's packets named by `o_hello ..` and hidden: 1.2M on five seeds. A low count on seed 0 is no
sign that a seed holds. All five seeds of one new module take three minutes, against an hour for the crate: in `crates/CRATE`, `cargo clean -p CRATE`, then `cargo verus focus $(scripts/verus-features.sh CRATE) -- --rlimit 4 --no-cheating
--smt-option smt.random_seed=$i --verify-module MOD --output-json --time-expanded`, with a target directory of its own. Do it before the long run.
The same day `get::asked::lemma_heard`, three calls and no body of its own, took 4.9M on seed 0 and ran out on seed 3: `retry_made` stood open in its `requires` only to be handed on. Handed on as the opaque `retry_fine`, built by the
caller, 0.17M on five seeds; splitting the calls off with `retry_made` still in the `requires` had left it at 12M on seed 2. Look at the `requires` before the body.

**After a merge, split the front of an exec fn before its proof (2026-12-25).** Three fns that passed at 6.6 to 7.65M on five seeds, each fell to a third by moving out what the rest never looks at again: `quictls accept` its header's parse
(`accept_dcid`, 68% to 33%), `shell part_work` its clock and draw (`part_seen`, 81% to 25%), `quic on_arrived_b` its closing lemmas in one (`lemma_arrived_rest`, 73% to 52%). Do not move a key or a pool out of a new fn to get there: each
return may leave a copy. Cut where the secret stays with one owner. A lone `hide` can go either way: `accept` got cheaper without its, `part_work` went from 83% to 99%. Try it, it takes a minute.
- **A lemma in a `broadcast group` has users no text names.** proof-callers says "no caller" and dev.sh of the edited modules passes, yet every module with
  `broadcast use GROUP` may rest on it (`lemma_marked_refl`, used by `mark_limited_b`'s early return: quic failed on all 5 seeds). Before removing one, or
  taking it out of a group, run `quick.sh CRATE` whole; better, call it by name where it is needed and keep it out of the group.
- **A cut that shows on seed 0 can raise the dearest seed.** `QuicServerG::accept` without one `hide`: 65.6% to 59.1% in dev.sh, and 7.03M to 7.15M over the seeds. A split (`open_first`) took it off the list. For a fn
  near 7M judge only by `rlimit-seeds.sh`. When the part split off makes keys, let the caller own the slots and pass `&mut`: a key returned by value is one more copy nobody wipes.

60. **Print the whole spec before you trim a lemma's `requires`.** A lemma cut below what its spec asks runs out of rlimit, it does not say "false", so each
    try after that measures nothing (move 39). `shell::critic::alert::lemma_sent_parts`: `sent_allowed` was read up to a page's end, five clauses short, and
    all of ten tries with other hides ended at 150%. With the facts back: 77% as it was, 39% with the witness in place of an `exists`, 12% with `hide(wire)` too (all in
    dev); a second hide put it over again. What named `wire` was the profile (move 15): thousands of `crypto!aes` instantiations in a lemma about frames.

**From cl-r9 (dev, seed 0).** A big witness passed in as a parameter and not returned with its ensures: 124% to 41%. A lemma over a huge step relation: one lemma that opens it and gives a flat predicate, a second that does the
arithmetic. A lemma that names `rx_of_kp(..)` ran out until it was stated over an abstract `rx: SpecRx`. Two `forall`-made closed predicates are equal only with the triggers of both. A `forall` with two parts triggered on
`w.ls[j].acts[i]` did not match; one `forall` per named spec fn did. `Map::submap_of` may not fire by itself (`lives::lemma_sub`). In an exec fn, a getter pair with its proof in a small fn of its own turned a hang into 67%.
**`dev.sh` does not compile the modules it is not given.** Two pushed commits were red though every module in them was green: callers of a changed signature (`closing_read.rs`), and a new `pub spec fn` in `master` whose name a glob import of
another crate already had (E0659, `closed_for`). Before a push: grep the name in all crates (`grep -rnE 'fn NAME\b' crates`) and all callers, and run `cargo check` or `scripts/quick.sh` of the crate and of the ones above it. A `use` that names a
proof fn fails in the plain `cargo check` too (it is erased): glob the module.

**A field that becomes two: keep the view, hide the join.** `PeerCids::retire_pending` was a queue and is a queue and a range; `retire_pending_spec()` is still the whole list, by an opaque fn of the two parts (`owed_of`), revealed in the
four fns that move them. The other forty clauses held word for word. With the join open, `evict_entry`, which touches neither part, ran out (150%; its closing block in a lemma, under 42%; dev, seed 0).
**Hides were the whole cost (move 24), and the split hid it.** `shell::key_early::lemma_came_acts` passed on seed 0 with 2.7M and ran out on seeds 1, 2 and 3. More hides: 46%. Split with the hides kept: still 46%, and 30% for a piece with nothing to
prove. The same pieces with no `hide` at all: under 4% each. A trivial piece that is dear means: take the hides out before you cut again.

## From cl-r8
- **Out of rlimit at a call: first ask whether each premise is there.** `H3ServerG::cancel` went from 3.0M to over 12M with a lemma call that asked for a fact true only with an exemption (`h3s_tx_all` at `None`) and
  one nobody had yet (`conn_peer_inv` at the entry). dev.sh prints ✘ beside the premise that fails; when it prints none, assert the premises one by one. A lemma that asks for a whole step relation where it reads one
  clause (`conn_reset_queued`) makes the caller prove the rest: 35% of the cap after.
- **Hides again, the plain case.** Glue lemmas of three calls over `server_ok_run` (`shell::waited_lives::lemma_rests_then`, `lemma_life_rests`) ran out at 150% with two to six `hide`s, even for an assert of what stood in the
  `requires`; `hide(server_ok_run)` alone, and a small opaque predicate with a lemma that opens it: 5% (dev, seed 0). Splitting and more hides had not moved them.
- **A new conjunct of a `wf` or `inv`: look first at the states between two steps.** One held at every exit and broke between `discard_b` and `complete`; `settled()` names such a state. Check the whole crate before the push:
  dev.sh takes the other fns' contracts as met. Then the `sat_*` witnesses, which need the conjunct of the empty state.
- **A new conjunct of a step relation (`observe_ok`) breaks the critics that build such a step**, in files no diff names (`critic::silent`): dev.sh on the
  changed modules was green, the whole shell run red. The history they build may be one the clause now rightly refuses: then narrow the history and its row, not the clause.
- **`forall` with an exemption: two facts, two `forall`s.** One quantifier with triggers for both the exempt stream and the others found neither; a twin for each (`h3s_quits::ends_kept`) passes.

## From cl-peak
- **A premise about a type's size can be asked at run time.** vstd specifies `core::mem::size_of`: its answer is the spec `size_of`. An exec `sizes_ok() -> r` with `r ==> sized()`, called once before
  boot, makes `sized()` a fact where a theorem had it as a hypothesis (`loader::load::boot_mem::sizes_ok`, `Units::lays`). It folds to a constant.
- **A peak, not a sum: `byteq::live`.** Where a step makes and drops buffers in a loop, the sum of the bytes asked says nothing. `within(a, b, keep, top)`: at most `keep` more held at the end, never more than `top` more on the way. It
  composes: after `within(a, b, k1, t1)` and `within(b, c, k2, t2)` comes `within(a, c, k1 + k2, max(t1, k1 + t2))`. State a loop's invariant from the state before the loop. Write `32nat`, not `32`, in its arguments: they are generic.
- **A chain of calls that each promise `within` doubles the cases at every call** (`a peak <= x or <= y`). State the running `within(*old(lv), *lv, kept, top)` every three or four calls (`rsa_arith_ok`: 7.1M on its worst seed to under 6M).
- **A loop near the cap whose clauses speak of a recursive spec: one lemma that unfolds the spec one step for all of them**, and the spec hidden in the loop (`load::pem::lemma_scan`: `pem_scan` over 8M to 5.5M).
- **A tracked token for a report** (`Budget::room(k)` gives a `Room` of `k` bytes; `byteq::room::copy_in(s, Tracked(b.room(z)))`, `requires s.len() <= rm.bytes()`) replaces `ask(z)` beside a copy with no change to
  the caller's sums, and then Verus refuses the copy without its report. Sixteen places in quic, tls and shell went over with no new proof line. A constructor that takes the Budget itself would have to be a cost
  root of ct-check (tools/ct-driver/expected-budget.txt), and has steps it does not pay; the token avoids both.
- **A split of a fn that holds a secret can break ct-check's reach** (tools/ct-driver/taint.txt): a helper with `&mut SigningKey`, or one that returns a value built beside the key, is a new fn the secret reaches. `load_end`
  went back to one fn, and `hide(c_build_config)` paid for it (116% to 58%).
- **A `return` inside a loop does not know that the ghost copy made before the loop is `old(x)`**: put `l0 == old(x)@` in the invariant when the ensures of the early exit needs it.
- **What a text gate cannot see, ask of the MIR.** `ctmir` decodes the shipped build's dumps; a pass over them is one spec (`marks`, closed under calls), a fixpoint that is checked and not trusted, and a pin file compared both ways
  (`ctmir::asks`). Write the prototype in Python over `target/ct/out/shipped/mir-*.json` first: it settles the rules in an hour and is a second opinion on the result.

**From cl-r9 (dev, seed 0).** A big witness passed in as a parameter and not returned with its ensures: 124% to 41%. A lemma over a huge step relation: one lemma that opens it and gives a flat predicate, a second that does the
arithmetic. A lemma that names `rx_of_kp(..)` ran out until it was stated over an abstract `rx: SpecRx`. Two `forall`-made closed predicates are equal only with the triggers of both. A `forall` with two parts triggered on
`w.ls[j].acts[i]` did not match; one `forall` per named spec fn did. `Map::submap_of` may not fire by itself (`lives::lemma_sub`). In an exec fn, a getter pair with its proof in a small fn of its own turned a hang into 67%.
**Hides were the whole cost (move 24), and the split hid it.** `shell::key_early::lemma_came_acts` passed on seed 0 with 2.7M and ran out on seeds 1, 2 and 3. More hides: 46%. Split with the hides kept: still 46%, and 30% for a piece with nothing to
prove. The same pieces with no `hide` at all: under 4% each. A trivial piece that is dear means: take the hides out before you cut again.
**`dev.sh` does not compile the modules it is not given.** Two pushed commits were red though every module in them was green: callers of a changed signature (`closing_read.rs`), and a new `pub spec fn` in `master` whose name a glob import of
another crate already had (E0659, `closed_for`). Before a push: grep the name in all crates (`grep -rnE 'fn NAME\b' crates`) and all callers, and run `cargo check` or `scripts/quick.sh` of the crate and of the ones above it. A `use` that names a
proof fn fails in the plain `cargo check` too (it is erased): glob the module.

## From cl-actok
- **Too many hides can be the blow-up.** A lemma that takes one conjunct out of `sent_allowed` (`shell::critic::fits::lemma_let_window`) ran out at 150% with twenty `hide`s, even with a goal that is one of its premises, and passed
  at 39% (1% for that goal) with none. Before you split, try the lemma bare, and with a trivial goal: if that one runs out, the context is at fault and not the goal.
- **An `if` in a trigger makes the quantifier useless** ("'if' cannot be used in patterns"): give the value as a parameter.
- **After a new clause, run the sat witnesses and the critics that build such a step**: dev.sh of the module you changed shows neither. Whole-crate runs in a worktree of their own let you go on editing.
- **Put a missing fact into the one shared definition its users already carry** (`only_close`: no padding), not into a new predicate beside it.
- **A lemma runs out with only a few hundred instantiations: look for a literal table that its context reaches.** `--profile` (in a copy of tools/dev.py: put it in `a`) showed `lemma_array_index` 211 times and nothing else: the 99 rows of the
  QPACK static table, in reach of every proof over `answered` or `rfc_decode_field_section`. `hide` does not take a body out of the context, `#[verifier::opaque]` does (no `reveal` in reach, no axiom). With `spec_static_entry` opaque critics fell from 120% to 35%.
  A `by (compute_only)` over an opaque fn needs its `reveal` in front.
- **A lemma that builds one arm of a big `match` takes what the arm needs under one opaque name** (`act_ok::ack_fine`, `count_fine`), and a second lemma gives that name: the same facts spelled out in `requires` ran out.
- **A lemma that fails with "rlimit" after a merge may be false.** Compare the definitions it opens with the merge's diff first: `frame_ok` had got narrower and our copy of the clause had not.
- **A lemma can pass or fail by which modules are checked with it.** `SendStream::lemma_idle_parts` passed in dev.sh and in one whole run, and failed in the next with its file unchanged. Say each case's conclusion as an `assert`, and do
  not lean on a trigger that happens to be there.
- **A dead `hide(x)`** (nothing left in the lemma that names `x`) passes in dev.sh and crashes the whole crate's run ("generated ill-typed AIR", fuel). `cargo check` does not see ghost-only modules, spec fns defined twice, or a
  private import after a merge that only they use.
- **One lookup in the run for each lemma**, and `lemma_run_len` rather than a reveal of `server_ok_run`.
- **After a spec fn becomes opaque, grep every `by (compute)` that runs through it.**
- **A clause of a connection step goes into the `*_STEP` tables of tools/sc_conn_view.py**, never into the generated files: a hand edit there is lost, and the gate that says so runs late. Run the text gates (sc_conn_view, proof-callers,
  rfc-quantity, carryovers) with each commit, not at the end.
- **What the statement counts over the acts against what the code counts in a field** (`burst` and `burst_sent`, `shell::burst_run`): prove `<=` and not `==`, and one lemma for each side of a restart: an act that starts the statement's
  count again needs nothing; where the code starts its own, name the act. Ask the crate below for the converse too ("nothing else starts it"), or the quiet steps have no proof.

## From cl-r7
- **Reproduce a seed's failure in dev under that seed**: copy tools/dev.py to a scratch directory with `--smt-option smt.random_seed=N` among its Verus arguments. Ten seconds a try, against half an hour for
  the crate; dev's figure and the gate's differ, so the gate still has the last word.
- **Find the dear part of an exec fn by cutting it**: a temporary `assume(false)` before a call, after it, and at the end, one run each (never committed; escape-gate refuses it). `send_path_datagram`:
  18%, 21%, 37%, and 78% whole, so half its cost was the last query. The ensures it had to unfold, asserted one after the other at the end: 66%.
- **A `requires` of thirty clauses, each unfolded by every query**: two opaque halves and a lemma that opens each. `sat::lemma_sat_open_inv_zc`: out at 150% on seed 3, 20% after.
- **An exec fn that takes the same step twice** (`H3ServerG::receive_rx`: the packets, then the reset tail) carries both step relations in every query after: one step in a fn of its own, 100% to 54% and 15%.

## From cl-received
- **A query that never ends or runs out is often a missing premise.** Before a split, look whether the statement is true without one more fact (move 39). Run one fn at a time with a time limit, one lemma per fact.
- **Before you thread a premise or an invariant, look whether a bundle the callers require has it already**: `grounds::ground` holds `conn_lawful`, `placed` and `pkts_told` of the connection behind each datagram sent. `theirs_last`
  was planned with a new conjunct through two crates; it needed two conjuncts in a quic definition that the shell opened already, and no lemma between.
- **A conjunct put into an opaque relation that is already carried reaches the crates above without threading**: its own lemmas prove it (quic `all_judged`, `lawful_at`), the last one reveals it. Then look at each lemma that rebuilds the relation.
- **State an invariant's step as `P(old) ==> P(new)`** where the relation must compose over calls that it does not hold before.
- A trigger cannot be an enum's constructor: name the thing in a spec fn. A new ghost module needs `#[cfg(verus_keep_ghost)]` at its `pub mod` (shell/src/lib.rs, quictls/src/api_spec/mod.rs) and at each `use` of it in a file the plain build compiles.
- **`dev.sh` green on the modules you touched hides failures in the users**: a merge or a changed definition needs the whole `quick.sh`. Two heavy Verus runs at once on 16 GB get one of them killed: one quick and one dev run at most.
- A merge resolved by a script: anchor the markers to the line's start, and grep the merged files for markers before the commit.

  Then compare the keys of docs/carryovers.tsv with every parent: a row whose text quotes a marker was swallowed by a pattern without the anchor, and only this comparison showed it.
- **Try the new modules on seeds 1 to 4 in dev before the crate's run** (move 65's copy of tools/dev.py; 13 s a seed). `walk_order::lemma_missed_more` 1.3M on seed 0 and 12M on two others, `sat::lemma_sat_open_inv_sent` 1.8M and 12M on three: the
  crate's run took 100 minutes to say so. The first was cut into one lemma for "a packet behind this one" and one for the longer list, with one `hide(opens_at)`; the second lost its two `assert .. by` around lemma calls and took the one fact it
  needs of a lemma with sixteen from a wrapper: at most 5% and 31% on five seeds.
- `dev.sh` does not run the borrow checker: `match r { Some(d) => Some(d@), .. }` in a ghost argument moves `r`, and only `cargo check`'s neighbour, the whole Verus run, says so. Write `(r->0)@`.
- **`reveal` of an opaque conjunction for the whole body lets every conjunct loose.** `key_early::lemma_came_acts` needed three of `told_by`'s four and died on three seeds of five after a merge that did not touch it (150% in dev). Splits and
  hides gave 9% to 50%, by the seed; `assert(the three) by { reveal(told_by); }` gave 5.5% on all of seven.
## From cl-owes3
- **A small lemma that runs out: first without any `hide`.** `hide(cut_told)` alone took a lemma of two calls from a few percent to 150%; four lemmas of `shell::home_replies` fell from 150% to 10% when every `hide` but
  `hide(server_ok_run)` went. A hidden spec fn cannot be matched by its body, and Z3 looks elsewhere.
- **`hide` helps where the body is dear and not needed**: `rfc_request_stream` in a lemma that only asks whether its result is an error (150% to under 10%), the entry's specs in `send_op_at`.
- **The names of the server's run cost by themselves.** In shell, a lemma over `run[k].slots[c].q` that also reasons on `q` runs out; state the reasoning of any `q` with the facts it needs, and call that (`lemma_gone_cut`, then `lemma_view_gone`).
- **Find a dear branch with a temporary `assume(false)`** at its start, in a copy: if the fn turns cheap, split that branch off.
- **Take out calls before you split.** Lemma calls left from an earlier version are the cheapest cut: each brings its `ensures`.
- **A step's lemma over a fold** (`ld_step`): prove what the step does to the one field in a lemma of its own, then `hide(ld_step)` in the lemma over the run.
- **A refutation of a clause with quantifiers in it** (`if owes_data(..) { .. }` in a lemma over the run's names) ran out at 150% whatever was hidden, and fell under 7% in three lemmas: one takes the clause apart
  into plain facts and one opaque predicate for its quantifiers, one shows the server's facts from that predicate, and the last, with the clause itself hidden, only calls them (`home_streams::lemma_data_kept`,
  `home_over::lemma_opens_kept`). The same for a list of ten `requires` handed on: one opaque predicate (`slot_view`).
- **"Holds nothing" as `forall|q| !s.contains(q)`**, not `s == Set::empty()`: the equation needs extensionality at each use.
- **A conjunct in a relation used both ways** (what a poll sent and what a loss took back) must hold both ways; put it in the caller's relation else.
- **A ghost mark in place of a `requires`**: a precondition that would go through many exec fns can be a field of the ghost state, set where it is known.
- **A stronger spec that many modules share: dev.sh on every module that names it, then the whole crate before the push.** dev.sh prints `NOT RECHECKED`; grep those names.
- **`git commit -a` with half-adapted files in the tree** pushed a head that did not verify. Stage by name.
- **A lemma that runs out on one seed in the crate's run and never in dev** (`critic::retried::lemma_beside`: 15% to 17% there, 12M on seed 1 in shell): take its text from target/rlimit-seeds/CRATE/logs.*/smt while the run stands, or from a run with
  `--verify-only-module M --verify-function F --log smt --log-dir D`, and give it to the pinned z3 with line 10's `random_seed` changed (a seed set before it is overwritten by the file). A second a seed. One `hide(accounts_woven)`: 2.8M to 3.1M on eight.
- **After a merge, `cargo check` says nothing of ghost code.** Two branches had each a spec fn `slots_held`, and a module that glob-imports both failed under Verus alone. A dev.sh run of one small module
  type-checks the names and signatures of its crate in a minute, but not the bodies outside its targets: a call with the old arguments passes (`lemma_next_woven`). Before the merge is pushed, type-check all of it:
  `cd crates/CRATE && cargo verus focus $(../../scripts/verus-features.sh CRATE) -- --no-verify` (5 min on shell). An explicit `use` of the one meant, under `cfg(verus_keep_ghost)`, goes before the globs.
- **Memory of the seed runs**: rust_verify takes 9 GB on quic. A dev run of 150 shell modules beside it had Z3 killed, and `rlreplay` then says "Z3 exited -9" for every other seed, so each runs whole.
  Beside a seed run, 45 modules at most and none while rust_verify is up. After a `timeout` on dev.sh look for the rust_verify it left behind.

## `hide` of an opaque function can crash a whole run

`hide(f)` where `f` is already `#[verifier::opaque]` says nothing, and in a module that reaches `f` in no other way Verus stops the
whole crate with `internal error: generated ill-typed AIR code: ... undeclared variable fuel%...`. `scripts/dev.sh` does not show it.
Leave such a `hide` out.

## A step relation that carries an invariant

To carry an invariant through many ops that already have a step relation (`written_same`, `crypto_kept`), add the conjunct
`inv(old) ==> inv(new)` to the relation. It is reflexive and transitive by its form, so the composition lemmas hold as they are, and only
the ops that move what the invariant reads have something to prove.

**From cl-actok, the last seed run**
- **Before you delete a broadcast lemma, look for its group.** "Uncalled" counts calls by name. A member of a `broadcast group` is used by every module that has `broadcast use` of the group; run those modules
  (docs/rca/2026-12-26-broadcast-lemma-deleted.md). Better: make it a plain lemma and call it.
- **A seed run whose seed 0 fails costs five Verus runs**, 75 minutes for quic. Run `scripts/quick.sh CRATE` (one run) first.
- **Four fns over the budget, one cut each**: an exec fn's rare branch (a close, a refusal) in a fn of its own whose contract is copied from the fn it ends in (`shut_gated_b`: 92% to 42%); two state steps in a row as one fn with the
  first one's contract (`settle_ids`: 78% to 55%); a loop's body as a fn (`stop_at`: 87% to 23%); the arithmetic half of a step lemma apart from its quantifiers (`lemma_mid_sums`: 113% to 28%).
- **`reveal` of four opaque halves of `wf` where one is read** (`ctl_credit_b`): 11.2M on one seed; `assert(entry_ok(..)) by { reveal(wf_entries); }` alone is 61% at most.
- **`hide(tls)` in a lemma that only carries `owes` or `owing`** (`critic::cut::lemma_fin_due` 94% to 7%, `rests_sent::lemma_cut_owed` 122% to 21%): the profile names `tls!ext.spec_find` and `subrange` at generation 25. The same
  lemma with sixty hides ran out: a `hide` has a price (`.._nondefault_fuel_definition`), and with three needless ones `born_on::lemma_takes_new` was at 88%; under 5% without them.
- **A definition that gains a conjunct breaks the lemma that carries it over a cut** (`polls_end` gained `work_ends`; `rest_held::lemma_cut_polls`): after a merge, `grep -rn` each opaque spec fn it touched and run every module that
  has a `reveal` of it.
- **A failed seed 0 need not waste its logs**: hard-link `logs.*` away before the run ends; tools/rlreplay.py's `run` gives each file under the other seeds. The dear files alone (153 of 3110 above 3.5M) say in a quarter of an hour
  what a new run says in two. It is no gate.

## From cl-recacts2
- **Hides again (move 14), measured on glue lemmas.** `quictls::followed::lemma_told_passes`, `lemma_told_stash`, `lemma_followed_receive`: over 150% of the cap with two or three `hide`s, 13% and less without. `shell::roads::lemma_road_at`: 72% to 97%
  with four to six, under 10% without, after five splits that gained nothing. Take the hides out first.
- **Two whole-crate runs at once do not fit in 15 GB** (6 to 7 GB each): one was killed, and `cmd > log; tail log` reported exit 0 for it. Keep `$?` of the check itself.

## From cl-actok, after the whole-crate seeds
- **A sequence literal beside a big spec: build it in a lemma that returns it.** `shell::critic::hello::lemma_a_header` made `Seq::new(3, |i| if i == 0 { .. })` of keys in the lemma that called
  `rfc_unprotect`'s reading: 7.1M; with `hide`s, or with `seq![..]`, over 150% of the cap. `lemma_only_keys(k) -> (keys, lg)`, which says only the lengths and element 0: under 5%.
- **An induction that chooses witnesses in its step: the step for one pushed element in its own lemma.** `shell::home_fits::lemma_sent_keys` 47% to 108% by the seed; with `lemma_sent_key` over `a.push(e)` 48% on all five.
- **dev.sh's cost can say the opposite of the whole crate's.** `quic::Connection::on_datagram_b`: an assert took it from 61% to 44% in dev, and from 7.16M to 7.26M in the whole crate. `scripts/quick.sh CRATE/MODULE` (real Verus, one module, 84 s)
  gave the whole crate's figure of its neighbours to the digit: take the cost of a cut from that. What helped was moving the proof of the one long `*_ensures_b` into a lemma over ghost states, with that spec hidden in the exec fn: 2.1M.
- **dev passes what real Verus refuses, both ways of `hide`**: a `hide` left behind when a step moved to its own lemma crashes the whole crate (`fuel%`), and a two-line wrapper with `hide(lifted); hide(owes)` ran out (150%)
  that passes with none. After any change to `hide`s run real Verus on the module: `cargo verus focus $vf -- --rlimit 4 --verify-only-module M` takes many `--verify-only-module` at once (40 of shell: 8 min).

## From cl-wake
- **Life and acts as parameters, not `let`s in the ensures.** A glue lemma whose contract said `let j = w.who[c]; let f = whole_of(run, units, m)[j]` in each clause ran out at 150%, with any choice of `hide`; with `j` and `f` as
  parameters and `f == whole_of(..)[j]` in the requires it took 10% (`gone_kept::lemma_end_late`, `lemma_ender_read`).
- **`hide` can cost more than it saves**: hiding `unit_ok`, `unit_turn` or `holds_back` in a lemma that calls lemmas over them took it over 150%; hiding the recursive folds (`time_of`, `closed_by_us`) in a lemma that only opens a definition took
  one from 150% to less than half the cap (`gone_tied::lemma_lasted`). Try each alone.
- **`hide(X)` in a `spinoff_prover` lemma from which nothing reaches `X` crashes the whole crate's check** (`undeclared variable fuel%..`), not dev.sh, which says "reaches nothing here and was left out": take it out. An opaque predicate with `X` inside does not reach it unless the body reveals it, a `requires` of it neither (`run_told`
  over `server_ok_run`). dev.sh remembers the line per set of targets: name one target more to see whether it still holds, and grep dev's output for it before a whole run (17 minutes lost).
- **A fact of one unit, over the run, for one field more in an existing record**: `gone::Else` had `till`, got `mute`, and the induction that was there carried it (one conjunct in `state_told`, one in quictls' `call_over`).
- **A lemma whose requires grew needs its users checked**: dev.sh takes a callee's contract as met. `grep -rn NAME crates` and give the users as targets.
- **A lemma over the run that a neighbour can push over is two lemmas in one.** `gone_tied::lemma_sent_in_turn` and `lemma_tied` (5% and 24% alone, 150% beside two new specs), `gone_kept::lemma_ender` (150%): hides, no hides and a module of their
  own did not steady them. One lemma for each fact of one unit, with `hide(server_ok_run)` as its only hide; the induction and the reasoning over sequences in another, whose requires have the facts flat. Then 2%, 20%, 10%, whatever stands beside them.
- **`reveal` one opaque relation in a body that carries the whole run, and it loops** (`gone_first::lemma_slot_after` 221%): a lemma of three lines that reveals it over its own arguments, called there.
- **A lemma near the cap is measured on five seeds in a minute: `for i in 0 1 2 3 4; do SEED=$i scripts/dev.sh TARGET; done`.** One seed misleads: a statement `assert` that is true by itself, `hide(due_at)` and `hide(hs_complete)` each looked like a gain on
  one and were 65% to 130% over five. Put the variants beside each other as lemmas of their own (`lemma_x_a`, `lemma_x_b`) and run them all at once.
- **Over a big `match` spec (`debt`, `act_ok`) find the one `hide` that counts.** `critic::cut::lemma_fin_debt`: `hide(tls)` alone 6% on all five seeds; hiding the frames, `ending` and `no_path`, or `tls` with twenty others: 150% on all five.
- **One lemma for "what this unit gave", with the two parts as its result** (`gone_kept::lemma_unit_parts`): three lemmas that each unfolded it took 80% and more, and 20% over its ensures.
- **Hides again (move 14), measured on glue lemmas.** `quictls::followed::lemma_told_passes`, `lemma_told_stash`, `lemma_followed_receive`: over 150% of the cap with two or three `hide`s, 13% and less without. `shell::roads::lemma_road_at`: 72% to 97%
  with four to six, under 10% without, after five splits that gained nothing. Take the hides out first.
- **Two whole-crate runs at once do not fit in 15 GB** (6 to 7 GB each): one was killed, and `cmd > log; tail log` reported exit 0 for it. Keep `$?` of the check itself.
- **dev passes what real Verus refuses, both ways of `hide`**: a `hide` left behind when a step moved to its own lemma crashes the whole crate (`fuel%`), and a two-line wrapper with `hide(lifted); hide(owes)` ran out (150%)
  that passes with none. After any change to `hide`s run real Verus on the module: `cargo verus focus $vf -- --rlimit 4 --verify-only-module M` takes many `--verify-only-module` at once (40 of shell: 8 min).
- **Seeds of one module in three minutes.** One whole-crate Verus run of the module (`--verify-only-module M --log smt --log-dir D`), then `z3` on `D/*.smt2` once per seed with `random_seed 0` replaced: 15 lemmas on seeds 1 to 4
  in seconds. `dev.sh` passed `shell::critic::cut_short`, whose lemmas `lemma_come_back_rejects` and `lemma_back_to_the_last_rejects` ran out at 12M in the whole crate. Splitting them with hides made four more run out; the same split with none, and the one
  `reveal` in a lemma of its own, gave 0.7M (moves 10, 14). Do this before the crate's seed run, which takes an hour and more.
- **A match over the acts of a run is dear for the one act that cuts a sequence.** `quic::api_spec::ld_thm::lemma_came`: 8.4M to 10.9M by seed. One lemma per kind of act, and the cut stated over plain sequences (`lemma_cut_kept`), gave 1.3M at most.
- **A `hide` has a price of its own, and two can cost more than none.** `critic::debt::lemma_due_stream`: 60 to 72% with `hide(tls)`, 124% with `hide(owes_stream)`, out of budget with both, or with either and any third. Its profile showed 376,000
  instances of `.._nondefault_fuel_definition`, the axiom that a `hide` brings in, and Z3 goes through it again at each case split. Try each `hide` alone before you add one to another. What held: the `match` arm as one equation with no premises (`lemma_stream_debt`, `debt(..Stream..) == (its conjuncts)`, `hide(tls)`: 28 to 30% on five seeds), and the old lemma calls it with `hide(debt)`. To see it: `--log smt --log-dir DIR` on the Verus command, then `z3 smt.qi.profile=true FILE`.

## From cl-actok, at the merge of cl-wake
- **Rebuild a `forall|n|` over a predicate in two steps.** `critic::gone::lemma_hasty_kept_rejects`, 97%: its two `assert forall`s moved to one lemma ran out on two seeds of five, with the same facts as premises.
  One lemma for one `n` (no quantifier), and the `forall` over it with every spec fn it names hidden: under 40% on five.
- **`x matches P { at, .. } && Q ==> R` does not bind `at` in `R`**: write `x matches P { at, .. } ==> Q ==> R`.
- **A predicate that both sides of a merge strengthened keeps both conjuncts, and then each `sat_*` lemma that builds it needs the premises of both.** `grep` the lemmas that prove its parts (`lemma_timer_told` had gained
  `tp_told`; three callers new on the other side did not have it). Two branches that split the same proof the same way leave twins: keep one.

## From cl-replies
- **Two arms that call fns with one big shared `requires`: prove it once before the branch.** `UnitsG::finish` 88% to 62% (dev, seed 0) by `assert(self.mid(..));` before its `if`; the closing lemmas of an arm in one lemma had gained nothing.
- **The end of a short exec fn over two big step relations, in a lemma of the views** (moves 44, 62): `H3ServerG::refeed_kp` 7.5M to 1.7M (quick.sh of the module, seed 0). `reveal` late or `spinoff_prover` alone made it dearer.

**A lemma with five `reveal`s that runs out on some seeds only: one lemma for each half of the goal.** `shell::slept::lemma_slot_wakes` was 47% on seed 1 and over 150% on seeds 2 and 4: it opened the server's view, the slot's timers and the
acts' folds in one query. Now one lemma reads the timers off the view, one each proves the idle half and the handshake half with only the `reveal`s it reads, and the parent opens the goal last: 35% to 37% on five seeds (dev).

## From cl-replies
- **An induction of two calls that carries the run, all three moves at once.** `shell::calm::lemma_calm_upto` (a `hide`, a base case, two lemma calls) passed five seeds before a merge and after it ran out on seed 3 alone, though
  2.1M on the others and 40% in dev on every seed, seed 3 too: dev does not show such a one, its cost for so little does. With the run's premises and the conclusion each under an opaque name, the base case in a lemma of its own and
  the public lemma a wrapper: under 7% on five seeds in dev. An induction that only hands facts on and costs over 1M is the next merge's failure.

## From cl-recvfix
- **New specs in a module near the cap disturb its lemmas, though none reads them.** Put them, with their lemmas, in a module of their own (`shell::early_home`, `shell::first_met`, `quic::walk_own`).
- **A new clause in a quic spec: `quick.sh` of every crate above it, not of the ones that failed to compile.** `walk_ok` got "to the first packet's ID"; quic and the shell's modules passed, and `quictls::qsg::sends::lemma_first_of` ran out:
  it recursed over the packets and had no case for one to another ID (moves 39, 60). dev.sh had named it under NOT RECHECKED.
- **One seed of one fn, with the seed gate's own count.** `dev.sh` said 0.8% to 1.8% of the cap for `quictls::api::sat_qs_rx_kp` on all five seeds; the seed gate 8,420,552 on seed 3. In `crates/CRATE`, `cargo verus focus $(../../scripts/verus-features.sh CRATE)
  -- --rlimit 4 --no-cheating --smt-option smt.random_seed=N --no-lifetime --verify-only-module MOD --verify-function FN --output-json --time-expanded` gave that very number, in 20 s a seed once the dependencies are built. The cure: the
  `reveal(h3s_step_receive_kp)` in a lemma over any keys (`sat_qs_rx_joined`), and no `hide` left in the parent: 336,092 at most.
- **A call dear for its one big premise: that premise in a lemma over the state before and after.** `UnitsG::finish` 6.98M (seed 0, whole crate), 80% to 82% in dev on five seeds; `assume(false)` put 66 points of it at the call of `finish_kept`,
  which asks for `mid`. With `lemma_mid_made(z0, *self, ..)`, the fields that stayed said by one struct update, 59%; the lemma 8%.
- **Hides, once more.** `shell::first_out::lemma_all_first_heard` 59% with two, 2.2% with none (dev, seed 0).

## A lemma about one arm of a big `match` (cl-audit)
`master::act_ok` and `master::debt` are matches over every act and every duty, and a lemma that opens one pays for all arms. On the slice of dev.sh, seed 0:
- State the arm: bind the value (`let x = Act::Pto { k };`) and assert the `match` with that arm alone and `_ => true`: 150% to 4% (`critic::timers::lemma_pto_timed`).
- Bind the duty and assert `debt(..)` and `able(..)` before `reveal(owing)`: about 53%, where five `hide`s gave 150% (`lemma_fin_due`).
- Move the lemma to the module that imports little: under 17%, same text plus `hide(ending)` (`critic::debt::lemma_fin_due`). Look there first for a lemma that already says it.
- `hide(tls)` in `critic::debt::lemma_reply_due`: 97% to 52%. A `hide` helps or hurts; measure each by itself.
- rlimit-seeds.sh run in the background inside `r=0; .. || r=$?; echo` ends with exit code 0 whatever it found: read the `seeds rc` line.

## From cl-interop
- **A bitsliced circuit against a table**: do not reason about bits of the packed words. One lane lemma (each AND, XOR and NOT commutes with "take bit i of every plane", `by (bit_vector)`) says that the circuit on 16 lanes is 16 copies of the circuit
  on one byte; `by (compute_only)` then runs that one on all 256 values, sixteen to a chunk (chunks of 32 ran out). `crypto::aes_sbox`.
- **Exec against a formula that is proved already** (`p256_group::rcb`): give the exec fn the ensures `pj(res) == rcb(..)`, field operation by field operation, and use the group lemma in the caller only. Where the loop carries `valid` and the decoded point, hide `fe`, `fe_ok`, `rcb`, `valid` and `dec`:
  `scalar_mult_ct` went from 96% of the cap to 18%. A constant built under hidden definitions needs a fn of its own (`proj_o`).
- **A table's size raised** (MAX_PATHS 4 to 16) breaks where 4 was written as a number: satisfiability witnesses (`seq![0, 1, 2, 3]`: build the table by a loop, prove "no slot is free" by induction and not by `reveal_with_fuel`), costs and bytes asked (`<= 5`, `+ 160`), `(v + 4) % 4`.
  `[x; N]` of a `Copy` struct: dev.sh knew its elements, the whole-crate run did not; write the elements out. A test may have the old size in it too: `cargo test -p CRATE` before the long runs.
  Write the constant's name when you write the bound. `path_slot(q) == q` for q below the size needs `lemma_small_mod` once, behind one quantified lemma.
- **Two worktrees and one `--target-dir`**: cargo hashes a workspace's crates by their relative path, so the second worktree links the first one's library if its files are older. A test "passed" on the code it was written to fail on. One target dir for each tree.
- **Reading a changed binary**: build the commit before on the same machine too (`git worktree add`, `scripts/ct-binary.sh` there) and compare per function with the counters of `anon.N` taken out. Against the tracked digests alone every fn looks changed when a line number moved.
- **A lemma's figure in the whole crate, for a minute's work.** `dev.sh` gave `shell::heard_out::lemma_led_here` 34% on every seed while the seed gate gave 6.4M on seed 0 and 11.7M on seed 2. The gate's own command with
  `--verify-only-module heard_out` gives the gate's numbers to the unit: `cargo clean -q -p shell --target-dir D/verus-partial`, then in `crates/shell` `CARGO_TARGET_DIR=D cargo verus focus $(../../scripts/verus-features.sh shell) --
  --rlimit 4 --no-cheating --smt-option smt.random_seed=N --verify-only-module MOD --output-json --time-expanded`. Without the clean it prints nothing and returns 0. The cure was the choice of the one `hide`: `run_ok` (which a callee
  wants whole) in place of `server_ok_run`: 1.0M on seeds 0 to 2; both hidden 105% in dev.
- **Before a `hide`, measure with none (moves 14, 24, once more).** `shell::critic::cut_short`: `lemma_shuts` 88% to 150% with its hides, under 8% with none; `lemma_silent_with_room_rejects` 150% with eight, 30% with none; `lemma_none_unsaid` 135% with six, under 8% with none (dev, seeds 0 and 2). What did the work was
  `#[verifier::opaque]` on the new arm (`shut_unsaid`), revealed in one lemma that only says what it is.

## From cl-actok
- **A lemma of nothing but calls, near the cap: a `forall` that it hands over in a `requires`.** `shell::attributed::lemma_for_dgram` took 86% to 126% for one call, though every premise asserted alone cost under 1%. The premise
  `forall|j| 0 <= j < ls.len() ==> ticks_ok(h, ls[j])` was proved again at each call; `hide`s and splits only moved the cost. One opaque name for it (`all_tick`): under 5%.
- **An induction over a run whose step does more than hand on**: name the run (`runs_whole`) and the view's lives (`world_at`) with opaque names, and keep the lemma that opens them apart from the one that has the `forall`.
  `shell::keys_live::lemma_live_upto`: 98% in the whole crate; its step in a lemma of its own with `hide(run_ok)`, `hide(led_of)`, `hide(grows)` still took 82% to 110%; with the two opaque names and no `hide` there, 16% at most.
- **Open the meaning of a value away from the run.** `shell::home_reset::lemma_whole_through` went from 1.8M to 12M at a merge that did not touch it, and `home_short::lemma_reached` stood at 7.2M: both opened `desc_spec` (what frame a descriptor
  stands for) among the facts of a run. One lemma of the frame, the descriptor and the byte alone (`lemma_desc_reached`), and the `choose` of the descriptor in a lemma of the connection alone: 2.3% on five seeds. Seven `hide`s instead ran out.
- **The numbers of `dev.sh` are for the modules named with it**: the same lemma read 86% alone and 126% beside two more modules, and only the four dearest are printed. Compare variants in one run, and give a margin.
- **A cap summed over the parts that a constant raises**: search the shell for the total (`theorem_mem_shipped`) before you raise it. The dev runs of the changed modules do not see it.

## From cl-speed
- **`by (bit_vector)` on 128-bit words**: a shift by a variable amount runs out of rlimit, and so does an XOR of sixteen 128-bit variables. Keep every shift a constant (recurse by `>> 1`, `<< 1`; a doubling chain for large ones), take a symbolic
  shift through vstd's `lemma_u128_shr_is_div`, and regroup a long XOR by small swap and rotate lemmas. A `broadcast` of commutativity and associativity together does not end. `crypto::clmul`.
- **A carry-less product by integer products** (`crypto::clmul`): operand classes four bits apart keep each nibble's sum under 16, so no carry is lost; the top four bits go by masked shifts. State the product as a Horner spec and prove it linear first.
- **A new exec fn in a constant-time path** needs `#[ct::secret(..)]` on every parameter derived from a secret, the public-looking ones too (`table_ct`'s point): ct-check says `reject .. ArgLabel`, after twenty minutes.
- **The object code of unrelated fns moves** when a crate gains a fn (two codegen units, other inlining): `rsasp1` took in five bignum helpers. Read for ct-binary per function against a build of the base on the same machine.
- **A lemma that gathers facts for one closing call: each group of its premises in a lemma, and no `hide` in what is left.** `shell::when_came::lemma_delivered_come` stood at 45% to 90% over the seeds. What the call took (`lemma_took_dgram`, 1.6%) and
  what is kept (`lemma_stash_next`) apart left 62% to 79%; whose the datagram is (`lemma_dgram_owned`, 8%) apart left 8.5% on all five seeds, and 131% on all five with `hide` of the two world predicates.
- **A lemma that opens anything of `master` with `hs_complete` in it (`debt`, `ending`, `no_path`, `discarded`) hides one name: `tls::server::spec_on_crypto`.** `shell::home_begun::lemma_challenge_paid` 129% to 4.3%, `critic::debt::lemma_due_probe` 120% to 6.5%,
  `settling::lemma_taken_ok` 110% to 20% on five seeds (dev). `hide` of the predicates themselves (`tls`, `hs_complete`, `ending`, the `owes_*`), alone or all twenty-five together, ran out on every try: they leave the step in the query.

## From cl-recacts2
- **A conjunct added to a spec that a proof rebuilds on another state** needs, for both states, the unfold of each field the conjunct reads: `quic::rfc_conn::lemma_rx_logged` takes `refused_new` to the connection with its log set, and failed only in the
  whole crate, with `dev.sh` green on every module that was edited. `grep -rn lemma_unfold_v_NAME` finds these users.
## From cl-resets
- **Module checks on seeds 1-4 find what a whole-crate run does not**: a fn that shares its module's solver process passes there and runs out alone (`shell::token_lives::lemma_tokens_given`, passing whole, 11.6M alone on three seeds).
  Run `dev.sh` on the changed modules and their users on every seed before the handover, not after it. A block added to a big lemma goes in a lemma of its own from the start (`quic::rfc_conn::lemma_sent_tied`, 9.1M on one seed of five).
- **A recursion over a run**: `hide(run_ok)` with `reveal` in the base case only took that lemma to 5.1M.
**A duty lifted at a wait (`shell::rest_echo`, 2026-12-27).** Three facts meet there: what the waiting slot's poll left, what the run says of
the client's one path, and what room the acts leave. One body that called for all three ran out three times over as splits moved the cost;
it passed with one lemma for each source and the premises handed between them under one opaque name (`may_answer`: handshake, table, window).
`reveal` it only where a fact is made and where the last step reads it. Verus refuses a `hide` inside a `match` arm.
## From cl-bugs
- **A green `quick.sh` is not the seeds.** `quictls::followed::lemma_stood_early` passed whole in `quick.sh` (checks answered from the incr cache) and failed on all five seeds. The fact it needed stood behind a `closed` accessor
  (`v_peer_ids().zero_len_spec()` in `conn_step_backlog_step`, the field itself in the clause above): call the generated `conn_vocab::unfold::lemma_unfold_v_f` on both states.
- **`dev.sh` can read far under the whole crate.** `quictls::qsg::given::lemma_pump_parts` with two more `hide`s: 27% in dev, 7.72M in the crate against 7.04M without them. `scripts/quick.sh CRATE/MOD` gives the whole crate's figure.
## From cl-recacts3
- **A subrange or prefix equality proved inline beside quantifiers costs half the fn**: moving "the packets of the `n`th act are this subrange of all sent" into a lemma of its own took `shell::probes::lemma_act_probing` from 96% to 51%.

## From cl-headroom
- **A fn near the cap whose end branches on the whole state** (a queue update, a close, a per-packet `match`): give the branch an exec fn of its own with a contract over ghosts of the old state. Over `&mut` one field, not `&mut self`, when it can:
  `quic::h3s_send::goaway` 75% to 39% with `queue_goaway(&mut PendQ, ..)` at 9%; `protect_kept_kp_c` 66% to 55% (`protect_kept_one_c` 17%); `conn::rx::on_gated_one_b` 96% to 40% (`close_gated_b`) (dev). A helper that closes needs the
  section's quote above it, and the mutant row that names the close moves to it.
- **One `=~=` over an accumulator in a loop** can be most of the fn: put it in a lemma over the sequences alone. `quic::protect::open_datagram_w`, `lemma_step_acc`: 100% to 22% (dev).
- **Before splitting, try the cheap ones**: `spinoff_prover`; take out each `hide` and `reveal` in turn; drop a lemma call (`lemma_sat_released_terms` 80% to 34% with one call less). A `hide` of a spec nothing reaches crashes the whole crate run.
## From cl-gone2
- **A `hide` of a spec that is not `opaque` can be the cost, not the cure.** `shell::born_shut` hid `server_ok_run`, `run_ok`, `led_of` and the like in lemmas that
  only pass them on: `lemma_was_born` ran past 12M, and was 152k with the `hide`s taken out (the module's worst went from over 12M to 1.5M). Lemmas split off to
  get under the cap were over it for the same reason. When a fn with a three-call body is over, delete every `hide` in the module and measure before anything else.

## From cl-hunt-h3
- **A packed-flags word that decodes to a struct** (`flags_sum(class, flags) == *s`): the struct equality, not the per-bit facts, is what costs, and it grows fast
  with the fields. `h3::qpack::section_dec::pack` stood at 27% with 14 flags; a 15th bit in the same word timed out, also split into helper lemmas with every
  field asserted. A new flag as a field of the record beside the word cost nothing.

## From cl-close-opened
- **A quantifier over `clocks(h)[k] <= q < clocks(h)[k + 1]` triggered on `clocks(h)[k]` feeds itself** (the term at `k + 1` instantiates it again): a lemma that
  only passes it on ran out with every other spec hidden. Name it in an opaque spec fn and reveal it where it is used (`shell::critic::busy::all_lucky`).

## From cl-recpaths
- **Every obligation after some point fails, `assert` of an `ensures` just assumed included**: something assumed diverges, and `--profile` shows nothing (a few hundred
  cheap instantiations). Bisect with `assume(false)`, then with `assert(x); assume(false)`. In `shell::paths_counted` the ones found were a `reveal(accounts_woven)`
  inside a gathering fn, an open `forall` spec in a callee's `ensures` (`all_taken`: `hide` it) and an `ensures` over `whole(..)[j]` with a prefix of `whole_of(..)[j]`.
  What got through: each in a lemma of its own over abstract `Life`/`Seq<Act>`, and the end stated at the last view, where no prefix or transfer is needed.

## A `forall` over an open spec in a `requires` (quictls, 2026-12-28)
`logrx::lemma_rx_log` gained `opens_each` (a `forall` whose body is the large open spec `opened_at`) and went from under the cap to 103%.
Three splits moved nothing; `#[verifier::opaque]` on the `forall`, revealed at its two users, took it to 82%. Try that before splitting.
The same day a new opaque conjunct of a bundle (`drops_by`'s `places_by`) showed as `rlimit exceeded` in callers, not as a failed assert:
they needed the `reveal` or a `requires` that had not been passed down (`qs_met::lemma_met_here`, `offs == walk_offs`).


## A tree in arrays (quic `route::owners`, 2026-12-29)
- **The ghost shape of an arena tree: keep the in-order slot list as what rotations preserve.** The links hold the shape (`rep`), keys never move during a relink, so order and membership are facts about `ino(shape)` alone and balance about
  heights alone; a write outside `ino(shape)` leaves `rep` (one lemma). Each arm's facts before and after the recursive call go to lemmas, and the relation the relinking ensures (`joined`, `removed`) is opaque: `ins`/`unlink` swung 71% to
  150% over five seeds with the lemmas' `forall`s in the exec body, at most 77% after. A rotation that regroups four sequences: the `=~=` in a lemma of its own (`lemma_regroup`; `rot_r` over 150% to under 35%).
- **textgate counts a ghost `Box::new` as an allocation site** (`MAX_ASKS` is full): a recursive ghost datatype holds its children in a `Seq` (`enum Sh { Nil, Node(Seq<Sh>, int) }`), not in `Box`es. It costs seed stability; see above.
- **Disk full:** `DEVFAST_HOME=/dev/shm/x` moves dev.sh's copy to RAM, `CARGO_TARGET_DIR` does it for quick.sh (about 1 GB each for quic).

## From cl-quicseeds
- **An exec fn's closing clauses, whole crate at once.** When: probes show the fn cheap up to its last call and dear at its return. Move: a proof fn over the old and new states that takes the callees'
  contracts and ensures EVERY clause, not the few that looked hard. `quic` `timeout_ends` 9.2M to 1.5M (`lemma_timeout_ended`, 1.7M); `on_datagram_body_b` 8.6M to 2.6M once `lemma_armed` said all of
  them (8.5M in one lemma, so its `took_all` half went into a helper it calls; two lemmas called side by side from the fn left 6.9M).
- **Seeds 1 to 4 of one seed-0 run, without rlimit-seeds.** Keep the logs (`--log smt --log smt-transcript --log-dir D` on the quick.sh command) and give each transcript to the pinned z3 with the seed line
  changed, through `tools/rlreplay.py`'s `run` and `deltas`; sum per fn over its files. A module takes two minutes, five seeds. rlimit-seeds deletes its logs.
- **`as nat` of a difference that may be negative says nothing**: a cost passed to a lemma goes as `int`.
- **A pinned fn near the cap, or a file mutant patches touch.** `rfc-quantity` hashes a pinned fn with its attributes and callees. `#[verifier::spinoff_prover]` on an unpinned neighbour verified before it in the module changes its shared solver:
  `quic` `recv_stream::lemma_recv_anchor` 8.2M to 4.7M by it on `lemma_polled_split`. Try two or three neighbours and keep one `scripts/rfc-quantity.sh` accepts. Written on the fn's own line, it moves no line (else `scripts/mutants.sh rekey`).

## From cl-recpaths
- **Every obligation after some point fails, `assert` of an `ensures` just assumed included**: something assumed diverges, and `--profile` shows nothing (a few hundred
  cheap instantiations). Bisect with `assume(false)`, then with `assert(x); assume(false)`. In `shell::paths_counted` the ones found were a `reveal(accounts_woven)`
  inside a gathering fn, an open `forall` spec in a callee's `ensures` (`all_taken`: `hide` it) and an `ensures` over `whole(..)[j]` with a prefix of `whole_of(..)[j]`.
  What got through: each in a lemma of its own over abstract `Life`/`Seq<Act>`, and the end stated at the last view, where no prefix or transfer is needed.
- **An open spec over a run's view in an `ensures` can cost the whole rlimit, with `server_ok_run` hidden and nothing wrong** (`shell::paths_run`): a five-line
  induction stood at 150% until the view (`rtt_view`) was `#[verifier::opaque]`, revealed where its body is used. It showed as rlimit only, and `assume(false)`
  in either branch alone changed nothing.
- **A lemma that reads `0 <= o` from `starts_at` must `reveal` it**: without it every later precondition fails and the error search then shows as rlimit.


## From cl-recpaths5 (2026-12-29)
- A lemma at 150% with few quantifier instantiations (`--profile`) is usually one fact the solver cannot get, not a big proof: put
  `assume(false)` after each statement in turn (bisect) to find the call whose precondition is missing.
- If a trivial `assert` then fails only after a callee's ensures with a `forall`, make that `forall` an opaque spec and reveal it
  where it is used.
- A lemma that needs an open `run_ok` for its callees only: keep the caller on an opaque `run_told` and open it in the callees
  (`unit_ok`'s `forall` cost 2.9M per instantiation here).

## From cl-recpaths-dgleft (2026-12-29)
- A hypothesis that loops by itself (`receive_mid_kp` outside its own modules: 150% in a lemma whose whole body is its `requires` and one conjunct of it): have
  a lemma that already unfolds it return the states and the conjuncts wanted, and `hide` it at the caller.
- `choose` over a copy of `path_failed`'s body with its inner `forall` inline ran out; with the inner `forall` named (`unanswered`) it took 6%.
- Recursive-fn lemmas that pass alone and run out in their module: move them to a module of their own (`shell/calm_road.rs`).

## From cl-recpaths6
- `hide` is not free: on `road_upto`'s thin callers, hiding `current_path`, `path_failed`, `led_of`, `whole_of` took a lemma with no
  work to 70-150% of the limit, and with every `hide` gone the module verified at 26% at most. Try without first.
- A `choose` or `exists` over a long body with a nested `forall` (here `path_failed`'s) is order-sensitive: fine in `dev.sh` seed 0,
  over in `quick.sh` or seed 1. Name the body as an opaque predicate, and get the witness by contradiction
  (`if !goal { assert forall|n| <body of the premise's exists> implies false }`).
- A recursive spec fn in a hypothesis or in a callee's requires (`current_path(..) == x`) can cost the whole rlimit in a lemma that only
  passes it along: name it as an opaque predicate and reveal it where it is proved and used.
- An `ensures` under a `let` block cost three times the same clauses written out (102% against 47%). When asserts of each clause pass and the
  postcondition does not, write the clauses out.
- Items added to a module can push an unrelated, stable lemma of it over on two seeds. Put the new family in a module of its own.

## From cl-recpaths-dgleft (2026-12-29)
- A hypothesis that loops by itself (`receive_mid_kp` outside its own modules: 150% in a lemma whose whole body is its `requires` and one conjunct of it): have
  a lemma that already unfolds it return the states and the conjuncts wanted, and `hide` it at the caller.
- `choose` over a copy of `path_failed`'s body with its inner `forall` inline ran out; with the inner `forall` named (`unanswered`) it took 6%.
- Recursive-fn lemmas that pass alone and run out in their module: move them to a module of their own (`shell/calm_road.rs`).
## A tree in arrays (quic `route::owners`, 2026-12-29)
- **The ghost shape of an arena tree: keep the in-order slot list as what rotations preserve.** The links hold the shape (`rep`), keys never move during a relink, so order and membership are facts about `ino(shape)` alone and balance about
  heights alone; a write outside `ino(shape)` leaves `rep` (one lemma). Each arm's facts before and after the recursive call go to lemmas, and the relation the relinking ensures (`joined`, `removed`) is opaque: `ins`/`unlink` swung 71% to
  150% over five seeds with the lemmas' `forall`s in the exec body, at most 77% after. A rotation that regroups four sequences: the `=~=` in a lemma of its own (`lemma_regroup`; `rot_r` over 150% to under 35%).
- **textgate counts a ghost `Box::new` as an allocation site** (`MAX_ASKS` is full): a recursive ghost datatype holds its children in a `Seq` (`enum Sh { Nil, Node(Seq<Sh>, int) }`), not in `Box`es. It costs seed stability; see above.
- **Disk full:** `DEVFAST_HOME=/dev/shm/x` moves dev.sh's copy to RAM, `CARGO_TARGET_DIR` does it for quick.sh (about 1 GB each for quic).

## From cl-quicseeds
- **An exec fn's closing clauses, whole crate at once.** When: probes show the fn cheap up to its last call and dear at its return. Move: a proof fn over the old and new states that takes the callees'
  contracts and ensures EVERY clause, not the few that looked hard. `quic` `timeout_ends` 9.2M to 1.5M (`lemma_timeout_ended`, 1.7M); `on_datagram_body_b` 8.6M to 2.6M once `lemma_armed` said all of
  them (8.5M in one lemma, so its `took_all` half went into a helper it calls; two lemmas called side by side from the fn left 6.9M).
- **Seeds 1 to 4 of one seed-0 run, without rlimit-seeds.** Keep the logs (`--log smt --log smt-transcript --log-dir D` on the quick.sh command) and give each transcript to the pinned z3 with the seed line
  changed, through `tools/rlreplay.py`'s `run` and `deltas`; sum per fn over its files. A module takes two minutes, five seeds. rlimit-seeds deletes its logs.
- **`as nat` of a difference that may be negative says nothing**: a cost passed to a lemma goes as `int`.
- **A pinned fn near the cap, or a file mutant patches touch.** `rfc-quantity` hashes a pinned fn with its attributes and callees. `#[verifier::spinoff_prover]` on an unpinned neighbour verified before it in the module changes its shared solver:
  `quic` `recv_stream::lemma_recv_anchor` 8.2M to 4.7M by it on `lemma_polled_split`. Try two or three neighbours and keep one `scripts/rfc-quantity.sh` accepts. Written on the fn's own line, it moves no line (else `scripts/mutants.sh rekey`).

## Context that a new premise brings (cl-echofull2)

- A quantified premise (`forall|j| .. known(ms[j])`) in a heavy context (a run's requires) can make the check of one call loop although each
  `assert` alone passes. Wrap it in an `#[verifier::opaque]` spec and `reveal` it in the one lemma that instantiates it (`blind_rest::all_gone`,
  `blind_recv::both_timed`).
- `hide(X)` in a fn whose context never names `X` crashes Verus ("undeclared variable fuel%X"). `dev.sh` then drops every `hide(X)` of the
  target set and remembers it, so other fns of the set "fail" at 150%. Check the changed fn alone (`dev.sh crate/mod/fn`), remove its `hide`.
- A precondition that does not hold shows as an rlimit blow-up (one call, 484%): read the errors above the profile first.
- A lemma over budget that splitting by cases does not save: give each fact that a heavy lemma gets from a call its own small caller, and state
  take/skip/concat equalities in generic lemmas over plain `Seq<T>` arguments. `assert(false);` moved down a body and `scripts/dev.sh` finds the
  line where the cost jumps (`assume(false);` before a line costs what stands above it); remove it before committing.

## Two traps met in `quictls::qsg::fed_one`

- `hide(f)` of a fn that nothing in the fn's context names crashes the verifier ("use of undeclared variable fuel%…"). Hide only what the
  signature or body mentions.
- A lemma with little in its body can still be far over the limit: the cost was in its `ensures` over an open spec fn of many conjuncts.
  Prove it from the parts in a lemma of its own, with the parts as its `requires` (150% to under 3%). Bisect with a temporary `assume(false)`
  and `scripts/dev.sh CRATE/MOD/FN`; take it out again. `quick.sh` had passed the fn that `dev.sh` showed at 148%: run the seeds before
  trusting a module.

- A thin wrapper (a `choose`, then two calls) over `server_ok_run` and `run_ok` took over 150% with `hide(server_ok_run); hide(run_ok)` and 10%
  with no hide (`shell::gone_road::lemma_road_view`).
- `hide(f)` of a `f` that is opaque-unable or already `#[verifier::opaque]` (`lives_are`, `gone_closed::stays`, `same_life`, `life_timed`, `ticks_ok`)
  can panic Verus with "use of undeclared variable fuel%..": delete the hide.
- A new module of proofs only needs `#[cfg(verus_keep_ghost)]` on its `mod` line, or plain `cargo build` cannot resolve its imports.

## From cl-gonemoved3 (2026-12-30)

- In `shell` run proofs more `hide`s can break a valid proof: `hide(run_ok)`, `hide(unit_ok)`/`hide(unit_turn)`, `hide(bytes_from)` or
  `hide(close_fits)` gave "Resource limit exceeded" that went away without them. `hide(server_ok_run)` alone has been safe.
- A missing precondition of a call reads as a rlimit, not as "precondition not satisfied". Put `assert(<each require>); assume(false);` before
  the call in a scratch copy and run `--verify-function` with `--output-json --time-expanded`: the one that costs 12000000 is missing.
- The same holds of a helper lemma you have just split out: if it costs 12000000 while the lines it took were cheap, compare its `requires`
  with those of every lemma it calls before bisecting further (here `tps_as` and the acts' equality, which `lemma_viewed` asks).
- An `assume(false)` inside an `assert .. by` block does not cut off what follows the block; put it at statement level.
- A big spec fn's unfolding in an `ensures` is paid for by every caller: state the bound through a small opaque spec fn
  (`later_room::close_within`).

## From cl-asleep22
- **A lemma spins when a plain fact it needs is inside an `opaque` predicate.** A bound like `0 <= s <= e` held by an opaque relation makes a later `d == z` over `take`s
  unprovable, and z3 runs out rather than saying which fact is missing (`took_read::lemma_packet_end`). Make the bounds plain `requires` beside the opaque name.
## A lemma call with history hypotheses in an exec fn (cl-newid5)
- **Find the dear statement by cutting the body**: `assume(false)` after each statement in turn, `dev.sh CRATE/MOD/FN` each time (in a second
  worktree, never committed). `server::tell_sweep` stood at 87% and one call, `wire::lemma_tally_sent`, was 77 points of it: its
  `h1.take(..) == h0` and `forall|i| h1[i] is Sent` were proved in the exec fn's context. A lemma of the case at hand with no such
  hypothesis (`lemma_tally_quiet`, the history the same) took it to 64%.
- **An exec fn with many postconditions over a big callee contract**: one proof fn that requires the callee's ensures and ensures the
  fn's (`lemma_datagram_done`: 89% to 48% and 46%; `lemma_sweep_done`: 56% and 32%). `hide`s in the exec body made it worse (over 150%).
- **A wrapper predicate over many conjuncts** can run out where each conjunct proves (`moved_ids`): state the requires directly.

When the fn is dear after the calls' facts are all in hand, move the reasoning to a proof fn first. If proving that lemma's `requires`
is then the dear part, wrap each call in an exec fn whose `ensures` is one opaque predicate of what the lemma needs, and have the lemma
take and reveal the predicates (`server::part_work`, cl-newid5: over 8M to 2.4M). One wrapper around both calls does not do it: their facts
meet again in its own context (15M).

## From cl-shutrest3

- The same two-line step (`reveal(shut_unsaid)`, then `gone_ok`) took 0.4M in `gone_held` and over 12M in `gone_past`: when a trivial lemma is
  dear, try it in a leaner module before cutting it further.
- `strip(a) == strip(f)` in the same context as `whole(..)[j]` and `whole_of(..)[j]` looped. Put the facts about a view behind an opaque
  predicate (`gone_stopped::slot_shown`) and the comparison in a lemma that sees nothing else.
- `dev.sh` remembers the `hide`s it dropped for a set of targets, so its warning stays after the `hide` is gone. `quick.sh` is what tells.
