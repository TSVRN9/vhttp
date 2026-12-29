# SMT declaration-order fragility: proofs that pass on one solver path (C11, phase 9b3)

Status: fixed for h3 in phase 9b3 Task 4b (the commit that adds this file). The gate covers h3. 9b4 extends it to every
crate.

- **Defect**: several h3 proofs verified only on the path Z3 happened to take. Any edit that changed the SMT query's
  shape (not its meaning) sent them past `--rlimit 4` or far up toward it. The trigger was 9b3 Task 4 (170a39b), which
  rewrote `build_headers` and removed h3's last `Vec::extend_from_slice` call. vstd's `extend_from_slice` spec was the
  only reachable item that put `View::view` before `Seq::new` and `array_view` in the crate's declaration order. Without
  it, every h3 module's SMT prelude lists the same declarations and axioms in a different order. The content is
  identical; only the order changes. To reproduce: run `cargo verus focus -- --rlimit 4 --verify-only-module
  qpack::field_section --log smt --log-dir DIR` in crates/h3 at 71994e6 (before) and at 170a39b with
  `smt_order_anchor` deleted (after), then diff `DIR/qpack__field_section.smt2`: only moved lines differ. The table is
  `scripts/quick.sh h3` (one crate run, seed 0) at 71994e6 and at 170a39b without the anchor:

  | fn | before | after the reorder |
  |---|---:|---:|
  | `conn::H3Conn::send_response` | 11,044,302 | fails (12,000,000) |
  | `qpack::field_section::encode_field_section` | 9,564,387 | 12,932,746 |
  | `qpack::field_section::decode_lines` | 885,720 | 8,891,693 |
  | `uni::UniStream::consume_control` | 2,722,003 | 5,524,092 |

  Task 4 shipped a stop-gap: a never-called `smt_order_anchor` fn holding one `extend_from_slice`. A sweep under Z3
  seeds 0-4 then showed the anchor only pinned one path. With it, 10 h3 fns still failed or exceeded their cap or
  ceiling under some seed: `send_response`, `write_response`, `encode_field_section`, `encode_name_line` and
  `encode_literal_line` failed (12,000,000); `decode_lines_bounded` reached 9,948,312, `RequestStream::on_data`
  8,207,462 and `request::lemma_frame_at` failed (seed 2).
- **Incidents**:
  1. 9b3 Task 4, above.
  2. 9b3 Task 4: `validate_request` gained a `requires`. That alone (bisected) moved `request::lemma_frame_at` from
     10,315,117 to 10,688,086, over its ceiling, through the shared request-module solver process.
  3. 9b3 Task 4, mutant 9b3-M2: a mutation that only changes an allocation argument also failed `build_headers`' cost
     postcondition, which it does not touch (a solver-path effect, not a real failure).
  4. Earlier instances of the same class are in `catalog.md` under C11: 4c T1 (`tls` `build_flight` 11.65M to 16.5M
     when an import added vest_lib's broadcast lemmas) and 9a pre I2 (`Reassembly::insert` 6.85M to 11.54M with no
     edit to it).
  5. 9b3 Task 8: two new proof fns (`lemma_encoder_stream_err`, `lemma_decoder_stream_err`) added beside the unchanged
     `qpack::instructions::lemma_encoder_stream_split` sent it to 10,077,156 at seed 0 (crate max before: 6,442,976 over
     5 seeds), and the unchanged-text `uni::UniStream::on_data` measured 10,498,662 in the same crate run. Fixed at the
     source, not by placement: the two split lemmas `hide(rfc_prefix_int)` (they use it only through
     `lemma_prefix_int_*`), which took them to at most 879,604 on every seed, and the new lemmas stay beside them. In
     the same task `uni::UniStream::determine` spread 1.54M-4.19M over seeds 0-4 (2.7x); its fix round moved its
     sequence reasoning into per-path lemmas behind an opaque `determined` predicate (1.58M-1.77M, 1.12x), and
     `on_data` likewise behind `fed` (2.32M-2.37M).
  6. 9b3 Task 9: the proof fns behind the constant 421/501 answers (`lemma_answer_421`/`_501` and the lemmas they call)
     measured 3.5M-4.9M in conn's shared solver process, though each only chains lemmas over hidden specs. A bisect
     pinned it to the solver's state, not the proof: the body of `lemma_answer_421` cost 1,840 alone, and 3.5M once its
     ensures restated a fact the last lemma call had just ensured. Marking every one of these lemmas
     `#[verifier::spinoff_prover]` took `lemma_answer_421` to 621,513 and `lemma_answer_501` to 896,005 (seed 0). Later
     in the task a one-unit cost edit in `conn::deliver` sent the unchanged-text `conn::H3Conn::uni_data` to 9,144,302
     (seed 1) and `conn::H3Conn::shutdown` to 8,205,126 (seed 3), both over the cap. Both are now spun off too, so their
     query no longer depends on what the shared process verified before them: over seeds 0-4, `shutdown` 4.72M-6.10M
     (3.50M-4.73M at Task 8; spinning it off does not lower it, it pins it) and `uni_data` 2.63M-3.98M. `shutdown` joins
     the Residual's list below for the next restructuring.
  7. 9b3 Task 10: moving `quic::avl` to `byteq::avl` (quic re-exports it) changed no proof text in quic but reordered
     its SMT context. In quic, which the seed gate does not yet cover (Residual), `Streams::gc` failed its cost ensures
     under seed 0 (1.19M, a real postcondition failure, not a timeout). The quic sweep at the move then failed
     `frags::lemma_merge_end` (12,000,000 at seed 3; at most 2.68M over seeds 0-4 before) and `frags::lemma_src`
     (postcondition, seed 3: Verus reported every sub-assertion proved, so the solver could not close an identical
     forall), and `h3_server::H3Server::lemma_flushed` reached 8,145,648 (seed 1; at most 3.60M before). In byteq,
     `avl::lemma_join_left`/`_right` doubled on every seed (max 0.58M/0.50M before, 1.23M/0.95M after). Fixes: `gc`
     states its cost step (`nonlinear_arith`); `lemma_src` became the per-position `lemma_src_at`, which its one caller
     invokes for its `k`; `lemma_flushed`'s per-stream body moved to `lemma_flushed_at`; `lemma_merge_end` is spun off
     (pinned, not fixed at the source); each `lemma_join_*` lost its post-recursion implication to a `_cat` lemma that
     `join` calls instead. No ensures was weakened. Caught by `scripts/quick.sh` (gc) and `rlimit-seeds.sh quic 5`, run
     by hand because the gate covers h3 only.
  8. 9b3 Task 12: a new spec fn in each module (`lines_free` in qpack/field_section.rs, `c_hfree` in qpack/huffman.rs)
     and edits to other fns there sent two untouched lemmas up: `field_section::lemma_name_out` to 7,957,651 under seed
     4 (0.35M-3.02M on seeds 0-3; at most 3.34M at 9b3 Task 6) and `huffman::lemma_code_inv` to 6,382,040 under seed 3
     (2.35M on the others). Fixes at the source: `lemma_name_out`'s inline sequence regrouping moved to
     `lemma_cat_assoc3` (now at most 79K on every seed); `lemma_code_inv`'s 256-entry table check is evaluated
     (`by (compute_only)` over `code_inv_upto(256)`, then `lemma_code_inv_upto`; at most 1.14M), not searched. Splitting
     the table into halves did not help (the upper half walks past the lower half's branches: 9.6M-12M). No ensures was
     weakened. Caught by `rlimit-seeds.sh h3 5`.
  9. Scaffold FD-8 (Task 18, phase-sc, 98dc6cc..1daf85b): the first crypto 5-seed sweep found three fns failing on
     main 71f5c09, none listed anywhere (closed row `mem-gcm-tag` said `gcm_tag_exec` was under 8M):
     `p256::scalar_mult_ct` (FAIL under seed 1, 12,832,856), `gcm::gcm_tag_exec` (11,714,254, seed 4) and
     `ecdsa::serialize_ecdsa_der` (8,253,186, seed 3); crypto had only ever been measured on seed 0. In ctcore,
     `wb_bb1` drifted from 4.85M to 6.87M after an unrelated split in its module, and `sanity_index_emits_idx` moved
     from 7,946,077 to 2,892,399 (down) with no edit to it. Fixes, proof-only (ct-binary digests unchanged):
     `scalar_mult_ct` to 989,743, `gcm_tag_exec` to 3,902,671, `serialize_ecdsa_der` to 683,775 (specs hidden, per-step
     lemmas), `wb_bb1` to 222,208 (`wb_bb1_stmt`); round 3 split `mont::mont_step` (7,652,653, seed 1) to 3,634,111.
     Caught by `rlimit-seeds.sh crypto 5` and `ctcore 5`, run from scratch copies because phase-sc had no seed gate.
  10. Scaffold Task 4 Step 0 (phase-sc-t4, removing crypto's `global`; merged into phase-sc at 6d7185c): with no proof
     edit, `mont::mont_mul` drifted to 8.04M (seed 3), ctmir `pipeline::insert_sorted` failed seeds 2 and 4,
     `json_inj::lemma_ftail` reached 7.85M and `policy::parse_manifests` 7.68M; the global also reached tls, where
     `client_hello::theorem_ch_fields_canonical` failed seed 2 (9.46M) and `server::lemma_drain_events` (7.48M),
     `ServerHandshake::on_crypto` (6.82M), `lemma_flight_shape` (6.46M) and `flight::build_flight` (7.41M) rose
     (tls max 5.05M with the global put back in a scratch copy). `hkdf_expand` took 15.7M until
     `hide(spec_hmac_sha256)`. Fixes at the source (`lemma_mont_rows`, an explicit last step, `hide(fitem)`, own
     provers, `lemma_ch_after_sid`/`lemma_ch_join`, `build_flight` split into `flight_kx`/`flight_tail` 5.60M).
     The merge into phase-sc (6d7185c) put Task 4's width-free ctmir context under H-B's accessors, a combination
     neither branch had swept: with no edit to them, `sem_sanity::fact_call_order` reached 11,031,733 under seed 4
     (1.8M-2.5M on seeds 0-3), `sim_run::lemma_run_from_jump` 7,426,370 under seed 0 (0.6M-1.7M on the others) and
     `sem_sanity::tiny_const` 6,313,715 under seed 4. Fixes (1396097): `fact_call_order`'s argument and destination
     steps moved to `order_call_args` and `order_call_dest` (max 1.16M), `lemma_run_from_jump` spun off (max 0.92M; pinned, not fixed at the source),
     `tiny_const` split by width (`tiny_const_wide` max 3.67M). The merge kept H-B's `lemma_ops_prefix` split (below)
     and dropped Task 4's `lemma_ops_good_extend`, which fixed the same failure.
  11. Scaffold CT-H H-B round 0 (phase-sc-hb, 62beffe, a proof-only accessor refactor in ctcore and ctmir): unrelated
     edits made `x_wt_args`' loop invariant unknown (fixed by `spinoff_prover`) and `nav`'s ensures unknown after a
     `base_v` edit (one assert); `sim_run::lemma_call_leaf` rose 33% from a literal no-op edit; and
     `sim_op::lemma_ops_prefix` already failed on phase-sc's base at 12,000,000 under seed 2 (split, 4.0M; Task 4 Step 0
     fixed the same failure independently on its branch, 1.28M).
  12. Scaffold CT-H H-B fix round 1 (2a305c5, e21caa7): adding `callee_frame` to ctcore `sem.rs` sent the untouched
     `sanity_index_emits_idx` from 4.65M to 7.87M (its statement step split out: 0.29M + 2.53M); I2's comment and
     `callee_frame` edits sent `lemma_run_from_jump` from 3.54M to 6.05M and `lemma_drop_facts` from 3.79M to 5.78M
     (back to 2.32M and 2.79M). In isolated per-fn runs `lemma_call_leaf` reached 8.54M and `lemma_drop_glue` 9.31M;
     the cause was the hide-fuel quantifier (Finding below), not vstd's `Seq` lemmas as the review's profile suggested:
     cutting `lemma_drop_glue`'s hides from 25 to 10 (stage lemmas in normal form) took it to 5.21M, and
     `lemma_call_leaf`'s from 16 to 11 took it to 4.63M, on every seed. With zero hides `lemma_drop_glue` hits
     12,000,000 on 2 seeds, so the hides that stop real unfolding stay.
  13. Scaffold FD-6 lane A (Task 16, d9aff89): splitting ctcore `intr_eff` into `#[verifier::opaque]` per-intrinsic
     arms revealed at their use sites sent untouched statement lemmas up in every module that reaches `run_from`:
     `sem_sanity::shr_ref` 1.94M to 4.97M (all five seeds), `lemma_index_stmt` 2.53M to 4.73M, ctmir
     `lemma_run_from_jump` 0.92M to 4.76M. Cause: an opaque fn's definition stays in every module's SMT prelude as a
     `fuel_bool`-guarded axiom, and Z3 explores it where nothing reveals it. Deleting those axioms from the logged
     `.smt2` of `shr_ref` took it from 5.2M to 1.55M. Fix: each arm is a `closed spec fn` whose definition is the ensures
     of an unfold lemma in `sem.rs` (`lemma_eff_*`); a closed fn's body is emitted only in its own module, and a use site
     calls the lemma. The same pattern serves `key_mark` (ctmir). The next intrinsic arm (CT-H's `heap_eff`/`heap_cost`)
     should follow it, not `#[verifier::opaque]`.
  14. Scaffold SC-1b (Task 21, phase-sc-t21): adding the spec-only module `quic::h3_server_api` (traits, spec fns,
     two `SlotType` impls) sent the untouched `ack_track::lemma_ack_range_is` from 1.07M (seed 0) to failing (12M) at
     seeds 1 and 2 of `rlimit-seeds.sh quic 3`; without the module it is 0.36M at seed 1. A focused run of the lemma
     alone passed, and `#[verifier::spinoff_prover]` alone did not help, so the module's added declarations, not
     shared solver state, moved the path. Fix at the source: the lemma now asserts each step of its arithmetic
     (`s0 == r[0].0`, the walk's smallest `== r[i].0`, both components of `ack_pairs(r)[i]`, the order facts of
     `ranges_ok`), and keeps the spinoff; seed 1 is then 0.10M. The seeds gate caught it before any commit.
  15. Two runs of one h3 source sent Z3 different text for 282 of its 1,486 checks (cl-incr, 2026-12-22). Verus's macro for enums
     (`verus_builtin_macros`, `enum_synthesize.rs`: a std `HashMap` of the fields) writes an enum's `arrow_*` accessors in
     an order that is random per process, and the order reaches the declarations of every module that uses the enum. So a verdict was
     never quite reproducible: the run of record draws an order nobody ran before, and all five seeds of `rlimit-seeds.sh` share the
     one order seed 0's run drew. No fn is known to have failed by it. `tools/incr/fixhash.c` fixes the order for the runs under
     `tools/incr/incr.sh` (quick.sh, prepush.sh). verify.sh does not preload it, for that would put it in the trusted base; there the
     order stays random, one more perturbation that the 8,000,000 cap below a 12,000,000 limit has to absorb.
  16. The seed gate never replayed shell or loader: each had five whole Verus runs (cl-incr, 2026-12-22). `tools/rlreplay.py` read the
     log's module line as `module NAME`, and a crate with a check in its root module logs `root module`; it refused, said so in a
     line nobody reads in a green run, and Verus judged every seed. So nothing was missed, only paid for. Closed: the root module is read, and
     the replay's demo fixture (`tools/gate-demos/rlreplay/mk.py`) now has its bit-vector query there, so the demo that wants both seeds replayed fails without it.
- **Escape**: the rlimit gate (`scripts/rlimit-gate.sh`, `tools/rl.py --gate`) and the ceilings ratchet
  (`scripts/rlimit-ceilings.sh`) measure one run under Z3's default seed. A number from one run says nothing about the
  margin: a proof can pass at 7.9M on that path and fail on the next. The ceilings file even recorded fns above the
  8,000,000 cap as accepted (h3 had four lines), which is what a one-path proof looks like from outside. No check varied
  the path.
- **Class**: C11 PROOF-BUDGET FRAGILITY (rlimit cap, Z3 perturbation across modules, import-triggered blow-up). This
  is its "Z3 perturbation" part, which the catalog left partial: a proof whose cost depends on the solver path rather
  than on the proof.
- **Catch**: `scripts/rlimit-seeds.sh CRATE [N]` (default 5) verifies the crate whole at `--rlimit 4` under
  `smt.random_seed` 0..N-1 and fails (`tools/rlseeds.py`) if any fn fails under any seed, or a fn exceeds its
  `tools/rlimit-ceilings.txt` line or 8,000,000 under any seed. It prints each fn's maximum over the seeds.
  `scripts/verify.sh` runs it for h3 after the rlimit gate. It also fails when Verus exits non-zero under any seed, and
  when every seed gives identical per-fn numbers (the seed option had no effect, so the sweep would be one run repeated).
  Since 2026-12-22 Verus itself runs under seed 0 only; seeds 1..N-1 give the same Z3 the SMT text that run sent with only
  its seed line changed (`tools/rlreplay.py`), which gave every fn of byteq, tls and quic the same count as a
  Verus run under each of seeds 0-4. A seed with a check that is not `unsat`, or any seed if seed 0's logs do not reproduce Verus's own rows,
  still gets its own Verus run.
  A seed sweep perturbs the solver path as an unrelated edit does. h3 passes 5 seeds under both declaration orders seen
  (anchor in and out). Passing a sample raises the bar; it does not prove robustness.
  - Fixing the instance (this commit): every flagged fn was restructured with no ensures, requires or exec change.
    Proof blocks moved into `proof fn lemma_*` with narrow requires (`lemma_line_out`, `lemma_name_out`,
    `lemma_literal_out`, `lemma_exact_out`, `lemma_section_step`, `lemma_section_out`, `lemma_prefix_zero`,
    `lemma_lines_*` over the new `lines_inv`/`lines_bounded_inv`, `lemma_write_wire`, `lemma_one_write`). Recursive
    and serialization specs a body only names as terms were hidden (`hide(rfc_field_line)`, `rfc_field_lines`,
    `rfc_decode_field_section`, `spec_prefix_int_bytes`, `rfc_req`, `rfc_headers`, `ctrl_preamble`, `goaway_frames`,
    `spec_frame_bytes`, `spec_varint`, `rfc_control`, ...). The profile of `send_response` showed why: 72% of its
    quantifier instantiations were vstd's `array_index` and `Seq::new` index axioms, reached through the control
    stream's serialization specs, which it never needs to unfold. To reproduce: at a76cacb with `smt_order_anchor`
    deleted, run `cargo verus focus -- --rlimit 4 --verify-only-module conn --verify-function H3Conn::send_response
    --profile --smt-option smt.random_seed=0` in crates/h3 (the top two quantifiers are vstd array.rs:57 and
    seq.rs:1403).
  - `smt_order_anchor` is deleted. h3 passes 5 seeds with the reorder in force, and also with the anchor added back
    (both orders checked).
  - h3's ceiling lines are all deleted: every fn is now below 8,000,000 under every seed.
  - Residual (owner 9b4, fill task GT-2): the gate runs on h3 only. Every other crate is still measured on one path; 9b4 extends
    `rlimit-seeds.sh` to every crate (and carries tls `build_flight` and the crypto/ctcore ceilings into it).
    Seeds are a sample, not a proof of robustness: 5 seeds bound the cost of the gate (about 2 minutes for h3). At
    9b3 Task 9's fix round (5 seeds): the h3 maximum is `conn::H3Conn::shutdown` at about 6.10M (text unchanged; it
    reached 8,205,126, over the cap, on one seed from a one-unit edit in `deliver` before it was spun off, incident 6).
    `conn::H3Conn::request_data` is at about 4.84M. The widest spreads among fns above 2,000,000 are the untouched
    `conn::H3Conn::lemma_step_trans` (0.49M-3.10M, 6.3x at Task 8) and `qpack::field_section::lemma_name_out`
    (0.48M-2.40M, 5.0x). `conn::H3Conn::uni_data` is spun off at 2.63M-3.98M. `shutdown` and `uni_data` are pinned by
    `spinoff_prover`, not fixed at the source. Carryover `rca-smt-conn-pinned` (owner 9b3) is closed by 9b3 Task 11.
    `shutdown` is split (`goaway_target`, `lemma_started`, `lemma_shutdown_sent`/`_none`/`_closed`) and `uni_data`
    (`lemma_fed_facts`, `lemma_uni_done`, `lemma_uni_cost`, the table invariant opened and closed by lemma), and
    neither is pinned: over seeds 0-4 `uni_data` reached 5,382,124 and `shutdown` stayed under 200,000. The pins on
    `request_data` and `request_data_new` went too (the request path is now `request_idle`, `request_feed`,
    `request_reject`, `request_data_new`); `send_response` keeps its pin.
  - Finding (9b3 Task 11): `hide(f)` is not free. Each fn that hides spec fns gets a
    `<fn>_nondefault_fuel_definition` quantifier, and Z3 instantiates it often. Measured at `--rlimit 4`, one fn each
    under `--verify-function`: `feed_req_ok` with 11 hides took 10.8M (174,019 instances of that quantifier in the
    `smt.qi.profile`), 0.19M with none. `shutdown`, once split, was 5.2M unpinned with 10 hides and about 0.12M with none.
    `lemma_feed_done` and `lemma_new_done` went from 5.4M to 1.7M and 2.5M when their 3 hides went. So hide only what
    would otherwise unfold, and measure: an opaque spec fn revealed in its own lemmas costs nothing at the use site, but
    its fuel-guarded definition still sits in every module that reaches it (incident 13); across modules a closed spec fn
    with an unfold lemma keeps it out. Confirmed in scaffold H-B (incident 12): of `lemma_drop_glue`'s 165,089
    instantiations, 108,221 were `..._lemma_drop_glue_nondefault_fuel_definition`, the single quantifier `forall id.
    fuel_bool(id) == fuel_bool_default(id) || id == f1 || ... || id == fN` (trigger `fuel_bool(id)`), so each hide adds
    a disjunct to every instantiation (136,420 decisions, 9,678 conflicts at 25 hides). Diagnostic: Verus's
    `--profile-all` reports only user-level quantifiers and misses it; for a fn that is costly with few user-level
    instantiations, log its query (`--log smt --log-dir DIR`), run `z3 -st smt.qi.profile=true` on the `.smt2` file and
    read the internal qids. Rule: prefer stage lemmas with normal-form ensures and keep each composer's hides to the ones
    whose unfolding it really avoids. quic's `frags::lemma_merge_end` was likewise pinned by `spinoff_prover` (incident 7, 1.00M-1.02M over
    seeds 0-4) and is fixed at the source: one lemma per ensures (`lemma_merge_ok`, `_view`, `_len`, `_hi`), no pin.
    Extending `rlimit-seeds.sh` to every crate in verify.sh is still open: carryover `rca-smt-quic-pinned` (9b4; the
    scaffold's fill task GT-2, ruling 2026-11-23, 9b3 final review B-I4).
- **Evidence**:
  - Gate demos (`scripts/gate-demos.sh`): "rlimit-seeds: passes seed 0, FAIL row under seed 1", "rlimit-seeds: over
    the cap under seed 1 only", "rlimit-seeds: over its ceiling line", "rlimit-seeds: a malformed ceilings line",
    "rlimit-seeds: a seed's run not clean", "rlimit-seeds: a seed that verified nothing", "rlimit-seeds: an empty seed
    log", "rlimit-seeds: identical runs (the seed had no effect)", each after "rlimit-seeds: unchanged fixture passes";
    and "rlimit-seeds.sh: verus exits non-zero under seed 2 only" (the script with a stub `cargo`), after
    "rlimit-seeds.sh (stub cargo)".
  - The h3 sweep: before this commit (170a39b/a76cacb sources, anchor in place) `scripts/rlimit-seeds.sh h3 5` failed
    on the 10 fns above; after it, `rlimit-seeds: h3 5 seeds ok`, with the per-fn maxima in the table below.

  | fn | max over seeds 0-4 before, anchor in | before, no anchor | after (no anchor) |
  |---|---:|---:|---:|
  | `conn::H3Conn::send_response` | fails | fails | 2,081,801 |
  | `conn::write_response` | fails | fails | 1,302,770 |
  | `qpack::field_section::encode_field_section` | fails | fails | 494,994 |
  | `qpack::field_section::encode_name_line` | fails | fails | 268,549 |
  | `qpack::field_section::encode_literal_line` | fails | 6,939,503 | 268,743 |
  | `qpack::field_section::decode_lines` | 6,078,961 | 8,891,693 | 346,753 |
  | `qpack::field_section::decode_lines_bounded` | 9,948,312 | 4,850,081 | 413,366 |
  | `request::RequestStream::on_data` | 8,207,462 | 8,585,106 | 2,528,260 |
  | `request::lemma_frame_at` | fails | fails | 1,221,972 |
  | `uni::UniStream::consume_control` | 4,792,014 | 5,524,092 | 1,888,490 |

  ("fails": a FAIL row under at least one seed.) The heaviest h3 fn after the change is
  `qpack::huffman::lemma_unique_bits` at 6,425,562 (untouched; under the cap).

## Incident 15 (2026-12-28): a shared process again

- **Defect**: at 355da8165 `ack_track::lemma_ack_range_is` (seed 3, over 12M; 89,416 on its best seed),
  `recv_stream::lemma_data_step` (seed 1, 11,260,512) and `streams::lemma_open_one` (seed 2, 9,610,300) went over the cap,
  though their own bodies had not changed.
- **How it escaped**: 048d3d38c dropped `spinoff_prover` from proofs that passed five seeds at the time, to save start-up
  time. In a shared process a proof's cost depends on what its module asks before it, so later additions to the module
  moved it. Merges run one seed; only the full check runs five over unchanged proofs.
- **Fix**: the three run in their own process again. The full check's five seeds stay the catch for the class, and a proof
  it names goes back to its own process.
