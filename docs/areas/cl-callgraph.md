# Area cl-callgraph: the gates

Aim: no unproved script carries a guarantee (project rule 4), and TRUSTED.md names none that does. Each gate ends as one of three:
**V** decided by a verified checker (`textgate::gate::run` on the tracked bytes, or ctmir's `run_ok`), **P** its guarantee is an ensures
Verus proves elsewhere, or **N** it carries none: it only puts something in front of a reviewer, and its header and TRUSTED.md say so.

## What each gate carries today

| gate (verify.sh) | guarantee today | goes to |
|---|---|---|
| textgate | escapes, conflict markers, module set, `Debug` | V, done |
| shell-calls | crates/os calls no fn with a `requires`, implements no trait with a contract. Nothing else checked it | V, done: `textgate::adapter::adapter_ok`; the script is unwired |
| ct-check, declassify-gate | the verdict is ctmir's; the shell compares some lines and step pins (cat-C13, cat-C19) and records Verus's flags (`vrun`, fd6-vrun-flags) | **V 2**: the comparisons into `run_ok` |
| deps-gate | the dependency set equals the reviewed list | **V 3**: Cargo.lock and the manifests are tracked bytes |
| cost-charge | no cost dropped between a callee and its caller | **P 4**: cost roots checked by ctmir on MIR; first check which of its files have a root |
| rfc-quantity, rfcq-shadow | none of the server's: it asks for a review of spec text | **N 5**, the residual claim being that the specs say what the RFC says |
| ct-binary | detects a change of the object code, no leak (aud-F16: code only) | N, already said; F16 to reproduce |
| rlimit-gate, rlimit-seeds | that Verus ran on every crate, with no cheating, is the claim's own premise | **6**: decide what of it a checker can read (Verus's JSON) |
| proof-callers, exec-callers | none (their headers say so) | N |
| carryovers, requirements, doclint, check-quotes, citations, duvet, acceptance, mutants, gates-wired, stub-gate, lint-scripts, gate-demos, test-gate, interop, clean-tree | none about the server: bookkeeping and tests | N; read each header |
| sc_conn_view, sc_rel, tls_twin, gen_* `--check` | the generated text is in the tree and Verus reads it, so a stale copy is a wrong spec, not an unsound proof | N; gen_tables' excerpts are a transcription row |

"Goes to" is the plan as read from headers and TRUSTED.md; a row is settled only when its step is done.

## Order

1. Done: shell-calls into crates/textgate (cat-C9).
2. Done: cl-carryover-bare-fn. Next the TRUSTED.md rows of N gates reworded or removed once checked true (5).
3. deps-gate into crates/textgate.
4. cost-charge: not here. phase-cl-costcid (docs/areas/cl-costcid.md, step 7) deletes it once every line of expected-budget.txt is `cost-rel`.
5. ct-check's comparisons and step pins into ct-front (cat-C13, cat-C19, mem-ct-spaces), then fd6-vrun-flags.
6. cat-C13's same-name fixture; aud-F16 (the imported constants are hashed since tools/ct_anon.py; to reproduce: a changed local .rodata table, one call site
   of two inlined, the linked binary), cat-C1, cat-C3-resid, cat-C16, mem-exceptions, req-duvet, the t1 rows, the two proof lists.

A retired script is unwired; the files to delete are listed for the reviewer.

## Done

- Reachability in tools/proof_callers.py (C30, docs/rca/2026-12-22-callers-cycles.md).
- The adapter's calls in crates/textgate (`textgate::adapter`, cat-C9).
- `fn:` evidence names one fn (cl-carryover-bare-fn); a row a branch adds and deletes is seen (cat-C3-resid 1).

## Known

- scripts/gate-demos.sh does not finish on a machine whose objdump is not the one docs/crypto-binary-digests.txt records: its ct-binary
  demos compare the real build. Seen on 2026-12-22 with 2.42 against 2.47; the untouched base 0e1ea4e8 fails there with the same lines.
