# Root-cause analysis (RCA)

User directive (2026-11-06, binding), verbatim:

> Whenever there's a bug or issue, I'd like you to do root cause analysis and reason about why it was able to occur in the first place, and then I'd like you to implement robust systems to catch them.

Earlier directive, also binding: prove as much as possible, so the project assumes only what Verus assumes (rustc, LLVM, Z3), and take no shortcuts.

## Entry format

One file per RCA, `docs/rca/<date>-<slug>.md`, or one bullet in `catalog.md` for a batch. Each entry has:

- **Defect**: what was wrong, where, and the fix commit if any.
- **Escape**: which check should have caught it and why it did not.
- **Class**: a catalog class (C1..C22), or a new one.
- **Catch**: the check that now fails on the whole class, not only on the instance.
- **Evidence**: proof that the catch fires on the original bug (a gate demo in `scripts/gate-demos.sh`, a mutant that fails, or the failing output).

## Order of preference for a catch

1. A proof obligation (an `ensures` or lemma Verus checks).
2. A verified checker.
3. A fail-closed `scripts/verify.sh` gate (missing input, empty list, or a tool that did not run is a failure).
4. A test.

A catch lower in the list needs a stated reason why a higher one is not possible yet.

## What the RFC-quantity gate guarantees (C8)

`scripts/rfc-quantity.sh` (tools/rfc_quantity.py) flags every bookkeeping read (a struct field, a non-vstd method, a name outside a call argument) in an `allowed_*err` predicate and the spec fns it reaches, unless a cited vouch covers it, and it forces a re-review of every vouch for a predicate whenever any text those vouches rest on changes: the predicate, the fns it reaches or calls (transitively), its pinned fns and the constants they name are pinned by a per-predicate sha256. The hash does not cover: exec ensures that pass a predicate its arguments beyond the pinned fns (`on_crypto`, `RecvStream::on_data`, `data_gate`; the rest is the refinement proof's job), the callees of pinned fns, re-exports (`pub use .. as`) in files that hold no hashed text, and constants named only by other constants (parked by ruling, 9r2 T4 re-review 2 R1-R3). It does not check meaning. Whether a vouch's reason is true is the reviewer's to judge, and the semantic catches are the proofs, rule 1c's non-vacuity lemmas and rule 1d's registered re-anchoring mutants (tools/mutants.tsv). That boundary is the ruling (9r2 T4): a residual of the same class past it is parked for those catches, not fixed by widening the gate.

## Files

- `2026-12-23-refused-key-not-wiped.md`: a configuration refused after it was built was dropped with its private key in it; it is handed back and wiped, and start-up's cost check has no excused drop left (tr-43).
- `2026-12-23-lost-secret-label.md`: a `Vec::push` made a ticked fn of ours lost the secret label the std call had, so `seal_ct` was no longer proved constant-time.
- `2026-12-22-flat-ticks.md`: budgeted fns paid one sum before a loop or an unbudgeted callee, so the charge was a promise; `ctmir::cost_ctl` refuses it in every body the server's turn reaches (C15).
- `2026-12-22-turn-constant.md`: MC-7, a turn's bound held by a constant of 1.4e17 that hid its `d` and `log n` terms (C15).
- `2026-12-22-pto-beside-loss-time.md`: a PTO was armed and fired beside another packet number space's loss time; the timer is specified over all spaces from RFC 9002 A.8 and A.9 (C20).
- `2026-12-22-pto-without-room.md`: a PTO was armed, fired and backed off when the anti-amplification budget had no room for a probe (C20).
- `2026-12-22-budget-fill-beside-tick.md`: 26 budgeted fns ticked a fill beside the budget-less `CapVec::new` that did it, and the relative-cost run skipped trait-impl roots; every shipped budgeted fn is now a cost root, the coverage proved (C15).
- `2026-12-22-budget-instances-unread.md`: the cost run covered items only, so the generic instances the server's binary runs (201 of 248 budgeted bodies) were roots of no run and nothing named them; coverage now ranges over every body of every dump, proved (C15).
- `catalog.md`: root causes of every bug found by review so far, the 22 classes with their catches and owners.
- `2026-11-06-empty-crypto.md`: first RCA entry.
- `2026-11-06-acceptance-parser.md`: RCA of the R4 parser's own bugs; the baseline history walk (closed, 9r2 R5).
- `2026-11-06-phase-9a-night.md`: RCAs of the bugs Phase 9a found on 2026-11-06, plus the open CRYPTO span item.
- `2026-11-07-audit.md`: the 2026-11-07 repo audit (tests not gated; reviewed fixes left off main).
- `2026-11-07-grep-exit-2.md`: a missing crypto report passed ct-check's reject check (grep exit 2 read as no match); grep_hits and the lint rule.
- `2026-11-09-audit.md`: RCAs of the 2026-11-09 audit's findings fixed in Phase 9r3 (F5: a green run names its commit and its Verus; F4: the mutant run at main's tip is a real run; F17; F13: interop in verify.sh and a shrink-proof test floor; F3: the roadmap and the carryover gate; F19 follow-up: evidence cited from deleted untracked dirs; F9: requirements.md's Status column and its gate).
- `2026-11-12-cost-sweep.md`: the 2026-11-12 grep sweep of non-worst-case sites on network-input paths (input to 9b2-9b5).
- `2026-11-14-remaining-costs.md`: 9b4's RCA of the sweep's misses (the sweep as a MIR gate, the semantic cost charge, VIR name resolution); a skeleton until 9b4 Task 16.
- `2026-11-16-rfcq-resolver-gaps.md`: gaps the 9b4 VIR shadow and its review found in the rfc-quantity resolvers (9b2's method-by-name resolution of `conn_spec`; View impls behind an implicit `@` never hashed; workspace impls run inside vstd generics, named only in `:impl_paths`, missed by both) and the type-position constants VIR erases.
- `2026-11-16-ct-binary-codegen-units.md`: ct-binary's structural checks named a shape (8 direct `ct_mask` calls in the RSA signer, `select_n` out of line) that held only through the codegen-unit partition; `#[inline(never)]` on every structurally named fn, `scripts/ct-inline-lint.sh`, and the owner's `select_n` rule; follow-up (2026-11-17): that `select_n` row counted a dead clone, replaced by the live-loop rules of `scripts/ct-structure.sh` (`pow_step_ct` out of line and straight, `eq`, `callers`, `nojcc-between`).
- `2026-11-13-gate-scan-scope.md`: the RFC-quantity gate read constants by bare name from every .rs file (tests, examples, generic parameters, other crates, qualified paths) and cut items at their first `;`; src/ only, whole items only, resolved through `use` lines and paths, ambiguity fails closed; the cost-charge gate's assert-only wrapper exemption, matched by bare name, now keyed by file and impl path, and byteq's src/ listed rather than named.
- `2026-11-14-cookie-merge.md`: h3's cookie merge copied the accumulated value per cookie line (quadratic in the HEADERS frame, 29.6 MB copied for a 32.7 KB frame), in the call that completes the frame; phase 9b3.
- `2026-11-16-smt-order-fragility.md`: h3 proofs that verified on one Z3 path only (removing the last `extend_from_slice` reordered vstd declarations and failed `send_response`); the seed gate `scripts/rlimit-seeds.sh` (verify.sh, h3; 9b4 extends it) and h3 restructured to pass 5 seeds; phase 9b3.
- `2026-12-01-conflict-markers-committed.md`: a lane merge committed unresolved conflict markers into TRUSTED.md and every gate passed; the verified crate `textgate` (`scripts/textgate.sh`) in quick.sh and verify.sh (C21).
- `2026-12-03-ghost-only-imports.md`: SC-3's spec-only named imports failed the plain build while every Verus run passed; quick.sh's Verus step now builds the crate plainly first (C22).
- `2026-12-06-byteq-root-unverified.md`: byteq's `root` feature (budget::mint) shipped via crates/shell while every Verus run verified byteq without it; one feature table now feeds every runner and E9's record (C22).
- `2026-12-03-gate-unwired.md`: the input-cost gate ran in no runner and broke unseen; retired, and `scripts/gates-wired.sh` (quick.sh, verify.sh) fails on any gate script neither runner reaches (C4).
- `2026-12-03-rfcq-pin-callees.md`: rfc-quantity hashed a pinned fn but not its callees, so splitting a pinned predicate into parts left the vouched facts unhashed; the digest follows pinned spec fns' free callees (C4).
- `2026-12-03-turn-unsatisfiable.md`: SC-3's `server_ok` admitted no `Io` observation, so `turn`'s statement was unsatisfiable; `Unit::Observe` and the proved `lemma_turn_satisfiable` (C9).
- `2026-12-06-quick-impl-rows.md`: quick.sh CRATE/MOD matched Verus rows by module, but impl methods are named by their type's path, so method-only modules failed; rows are matched by crate under `--verify-only-module` (C13).
- `2026-12-06-ct-root-ambiguity.md`: an instance-less closure item named `..::<impl X>::f::{closure#N}` matched every CT root, so no root of quic, tls or quictls could pass; closure items now match only `}`-ending roots, and a fixture pins it (C12).
- `2026-12-06-ct-roots-unchecked.md`: crypto::siphash's two CT roots (std row for `u64::wrapping_add`, an unnamed param, no vector, no label pin) and `sat_ConnApi`'s `[u8; 0]` locals in the shipped quic dump reached phase-sc unchecked; ct-check.sh in verify.sh is the catch and failed closed (C4).
- `2026-12-07-ct-generic-item-ambiguity.md`: h3's instance-less generic `ReqStream::<H>` items matched every CT root, so every h3 root was ambiguous, hidden behind the red E9 block since H3-HC; `item_may_be` is now exact for every instance-less name with a `<` (head and tail kept, proved against `may_key`), and two fixtures pin it (C13).
- `2026-12-07-quick-ct-set-drift.md`: quick.sh skipped ct-check for tls, quictls, os and server changes; its CT crate list now comes from ct-lib.sh's shipped_crates (C4).
- `2026-12-07-conn-limits-kept-matches-scope.md`: QS-4's `conn_limits_kept` chained two `matches` across `==>`, so Verus scoped the second over the implication and the relation was false whenever the old view had no streams; witnesses at views with and without streams now hold every step relation (C25).
- `2026-12-07-ct-scope-pem-unlisted.md`: TRUSTED's CT check scope row omitted shell's PEM/base64 decode of the key file, which branches on secret characters; now listed (sc-load-pem-ct), the class catch is a ct-front taint reachability check (sc-ct-taint-reach) (C1).
- `2026-12-07-tls-kx-tick-below-work.md`: tls's fixed budget ticks for P-256 (`K_P256`) and the CertificateVerify signature (`K_SIGN`) are below the work `p256_public_key` and `rsasp1` now state (about 2.3x and 50x for RSA-2048); catch: bind the callees' costs at the ticks and assert them covered (sc-tls-kx-cost) (C23).
- `2026-12-07-ct-scope-unlisted-reach.md`: the same row left out 138 more fns the key file's bytes reach (152 reached paths outside the roots, 14 of them named) (shell's load path, tls's config build, std's allocator, drops and copies); none a new CT violation, each now a reasoned entry of tools/ct-driver/taint.txt, and the class is caught by ct-check's proved taint run (sc-ct-taint-reach) (C1).
- `2026-12-07-quick-binary-dependents.md`: quick.sh ran ct-binary only for crypto changes, but ct-binary also digests the crypto fns each dependent calls; VN-B's quic `copy_at` call left phase-sc's ct-binary red for four merges; quick.py now adds it for crypto's direct dependents (C4).
- `2026-12-07-conn-view-assoc-spec.md`: sc_conn_view could not bridge QT-2's associated spec fn `Connection::complete_close_ok` (`--check` crashed, failing closed), and the agents' gate set never ran it, so ConnApi's generated files lagged QT-2's ensures; the fn is now a module-level free spec fn as the generator expects, and cheapgates runs the check (C4).
- `2026-12-07-conn-view-opaque.md`: sc_conn_view copied QT-2's `#[verifier::opaque]` onto `v_read_same` but emitted its unfold and bridge lemmas without a reveal (and the sat witness never revealed it), so they failed in Verus (fail closed); opaque accessors are now revealed in their own lemmas, and any other verifier attribute on an accessor is refused (C27).
- `2026-12-07-sc-rel-stale.md`: no gate ran `tools/sc_rel.py --check` and module splits left it unrunnable, so its four relation files were hand-edited; `qs_ensures_feed` lost QT-2's `feed_allowed_err` acceptance clause at `QuicServerApi::receive` (C4); open, carryovers `sc-rel-stale`, `sc-qs-feed-acc`.
- `2026-12-07-sat-open-vacuous.md`: ConnApi's `sat` witnessed every relation at a Closing view only, so its Open-guarded clauses were vacuous there; SAT-OPEN added an Open-state witness (`conn_sat_open`) and sc_conn_view's check that every ConnApi relation has both (C28).
- `2026-12-07-h3s-contract-gaps.md`: H3-4 found `H3ServerApi` unprovable over `ConnApi` and `H3Api`: a peer's STOP_SENDING before a request's first data lets h3 hold a request whose transport slot was freed, so G1 fails (C9; ruling H34-R1, the slot held until the glue releases it); seven getters without a budget and `free_teardown` have no `ConnApi` counterpart, and the glue's 1 MiB cap cannot hold an application-sized response (C25); open, carryovers `sc-h3s-g1`, `sc-h3s-api`, `sc-h3s-resp-mem`.
- `2026-12-08-comment-deferral-template.md`: 69 `ponytail:`/`shortcut:` comments (and exception reasons and tool headers) recorded gaps against rules with no tracker; COMMENT-FIX filed the rows and added `tools/comment_gate.py` to carryovers.sh.
- `2026-12-08-clienthello-size.md`: the 64 KiB handshake body and 16 KiB CRYPTO buffer refuse legal ClientHellos; closed by stating the refusal in RFC 9000 §7.5's measure (`theorem_hs_floor`, `lemma_crypto_floor`; ruling CCF-R5).
- `2026-12-09-conn-cf.md`: the §9.3.3 old-path challenge could be starved of a challenge slice, the spin bit flipped on another path's CID, and queues shifted their front; probes keep two slices, spin redrawn on the active path only, `SmallQ` ring (C4, C29).
- `2026-12-08-lemma-stale-premise.md`: `lemma_pend_poll`'s premise went unsatisfiable under CONN-EVCAP while it had no caller (C30); tools/proof_callers.py makes every proof fn called, a witness, or listed with a reason.
- `../roadmap.md`: every phase, its status and order, and where each audit finding went; `../carryovers.tsv`: every carried item with its owner phase and closing evidence (C3), checked by `scripts/carryovers.sh`. Evidence lines cite a demo, a mutant id, a test or a commit, never a path under `.worktrees/`, `.superpowers/` or `/tmp`.
- Tools: `tools/check_quotes.py`, `tools/citations.py`, `tools/rfc_quantity.py`, `tools/ratchet_walk.py`, `tools/rl.py`, `tools/verus-pin.txt`, `tools/test-floor.txt`, `tools/carryovers.py`, `tools/requirements.py`, `tools/mut.py`, `tools/mutants.py`; gates: `scripts/lint-scripts.sh`, `scripts/clean-tree.sh`, `scripts/check-quotes.sh`, `scripts/escape-gate.sh`, `scripts/acceptance.sh`, `scripts/rfc-quantity.sh`, `scripts/rlimit-gate.sh`, `scripts/rlimit-ceilings.sh`, `scripts/rlimit-seeds.sh` (with `tools/rlseeds.py`), `scripts/declassify-gate.sh`, `scripts/deps-gate.sh` (with `tools/deps-allow.txt`), `scripts/test-gate.sh`, `scripts/test-floor.sh`, `scripts/interop.sh`, `scripts/carryovers.sh`, `scripts/requirements.sh`, `scripts/ct-report.sh`, `scripts/ct-lib.sh`, `scripts/mutants.sh`, `scripts/gate-demos.sh`.
- Mutant registry (C6): `tools/mutants.tsv` and `tools/mutants/<id>.patch`. A mutation that a review or plan runs by hand is added as a row (id, crate, module, the fn whose verification it must break, tests that must fail, the expected-failure regex, origin) with its `git diff` as the patch, so it is re-run mechanically instead of once. A patch may also touch a path dependency of the row's crate (its Cargo.toml `[dependencies]`): the run then verifies that dependency whole on its own before the row's fn must fail, so a patch that breaks the dependency's own proof is not a kill. A kill is a postcondition, precondition, assertion or loop-invariant failure matching the row's regex, never rlimit.

## The ratchet files and the history walk (R5)

`tools/acceptance-baseline.txt`, `tools/rlimit-ceilings.txt` and `tools/rfc-quantity-open.txt` only shrink; `tools/test-floor.txt` (its history ratchet `scripts/test-floor.sh` was retired 2026-12-13, owner: tests carry no guarantee; formerly `ratchet_walk.py` floors mode: the floor is each crate's highest value in history and a line once present stays); `docs/carryovers.tsv` keeps every row id it ever had (`scripts/carryovers.sh`, ids mode: a row is closed, never deleted). On a branch each is compared with the merge-base's copy. On main `tools/ratchet_walk.py` walks the first-parent history from the commit that introduced the file: the floor is the keys present in every copy, each at its lowest value, and HEAD's copy and the working tree must lie within it. Growth that was shrunk back before HEAD passes (a fast-forwarded WIP commit, a reverted mistake); growth that persists, or a shrink followed by a re-grow, fails. A git error or a shallow clone fails.

There is no reset. Open item: a toolchain upgrade that raises measured rlimits cannot land on main while the ceilings floor holds; design the upgrade path in the phase that upgrades the toolchain.

## Before merging a branch

On main, every commit at main's tip (merges to main are `--no-ff` only; anything else that lands there is gated the same) must carry a `tools/mutants-last-run.txt` written for exactly its tree: `scripts/verify.sh` fails unless the file names this commit's `crates/` tree and its `tree` hash (crates/ plus the root Cargo.toml, Cargo.lock and rust-toolchain.toml), the committed tsv's blob, the pinned Verus version (`tools/verus-pin.txt`) in its `#` line, and every registry id as `pass` with its patch's blob; then `scripts/mutants.sh verify` runs every mutant again (`run --out target/mutants/mutants-fresh.txt`) and `python3 -I tools/mutants.py same` requires the fresh file to equal the committed one, `#` lines aside. On a branch verify.sh runs `scripts/mutants.sh check` (every patch still applies, with no line offset, and every `allowed_*err`/`*_allowed_err` spec fn under crates/ is named by some row) and, once crates/, the root Cargo files or the registry differ from the merge-base's, the same run-file gate (`python3 -I tools/mutants.py gate-branch .`), so a stale run file shows before the merge; while they equal the merge-base's no run file is demanded. So the last steps on a branch are:

1. Merge main into the branch, so the merge into main changes nothing.
2. Set the phase's status in `docs/roadmap.md` to `merged`, its plan / merge cell naming a commit of the branch (it must be an ancestor of HEAD; the merge commit cannot name itself, and a direct commit on main costs another full verify with the fresh mutant run, so the next phase's main-merge step re-points the cell, as b41a1cf did for 9a2): `scripts/carryovers.sh` then fails while the phase still owns an open row of `docs/carryovers.tsv` or a TRUSTED.md removal cell, and after the merge the `Merge phase-<id>` commit requires that status.
3. Run `scripts/mutants.sh run` after the last commit that touches crates/, the root Cargo files, `tools/mutants.tsv` or a patch. It applies each patch alone in a throwaway git worktree and needs every mutant killed; rlimit is not a kill. It refuses a Verus other than the pin's (`verus --version` and each JSON's `verus` object). Keep its log in the branch's evidence.
4. Commit `tools/mutants-last-run.txt`.
5. On the clean branch tip, `python3 -I tools/mutants.py gate .` must pass.
6. `git merge --no-ff` the branch into main. The merge commit's tree equals the branch tip's when main has no new changes, so the run file holds.
7. Run `scripts/verify.sh` on main after the merge: it is the only run of the main gate, of the fresh mutant run (86 mutants: 1135 s with the default 4 parallel workers, 1263 s serial, measured 2026-11-10; CPU-bound, so slower on a busy machine) and of the history walks.

If a change to crates/ makes a patch stop applying, or apply only at an offset, regenerate it: `git apply` what still applies, redo the edit, `git diff > tools/mutants/<id>.patch`. Then re-run.

Trust boundary (accepted): the run file is plain text that git alone can produce (audit F4). On main it is no longer an unchecked attestation: verify.sh at main's tip re-runs every mutant under the pinned Verus and fails unless the fresh run kills each one and equals the committed file. On a branch it is still trusted: `gate-branch` checks only that the file is fresh (this tree, tsv, patches, Verus version, every id `pass`), and only the run's own log ties a `pass` line to a run; a forged branch file fails at main's tip after the merge, not before. The fresh run assumes each kill is deterministic under the pinned Verus and rlimit.
- `2026-12-22-callers-bare-names.md`: the uncalled-lemma gate counted a lemma as called when any lemma of its name was (C30); tools/rust_names.py now resolves each call, and five other gates refuse duplicate names.
- `2026-12-22-callers-cycles.md`: the same gate asked each lemma for a caller, so a group that only calls itself passed (C30); it asks for a path from a root now.
- `2026-12-22-burst-never-reset.md`: nothing called `RecoveryApi::burst_reset`, so the 12,000-byte burst limit bounded a connection's life; the composed steps now state the reset and the gate's liveness is an invariant, and `scripts/exec-callers.sh` lists every exec trait method nothing calls (C9).
- `2026-12-22-evidence-off-history.md`: four carryover rows were closed on a commit of an unmerged local branch; carryovers.py now requires `commit:` evidence to be an ancestor of HEAD (C3).
- `2026-12-22-llvm-suffix-digests.md`: ct-binary listed imported anonymous constants under LLVM's `.llvm.<module hash>` suffix, which moves with any line of crypto's source; the `I` lines now hold the constant's content (C13).
- `2026-12-22-box-two-names.md`: a box rustc copied was two values in the MIR model, so a secret written through one name was missed
  through the other; a body that writes through a box now copies nothing that may hold one (`sem::names_ok`).
- `2026-12-22-shellcheck.md`: the gates asked `/bin/sh` for `pipefail`, a `for x in $(cmd)` hid cmd's failure in two gates, and a check passed when it could read no script; one shell (`#!/bin/bash --posix`) and ShellCheck, both in lint-scripts.sh (C4).
- `2026-12-22-mem-grown-vecs.md`: the names' trie and the TLS configuration were charged by how a `Vec` is remembered to grow, or by a ghost flag no clause tied to the buffer; each buffer is now made once at its size (`CapVec`, `Octets`), so the proved length is the capacity (C1).
