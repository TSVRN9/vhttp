# The uncalled-lemma gate matched callers by bare name (phase cl-callersfix; found 2026-12-22 by req6-lift)

Status: fixed on phase-cl-callersfix. Class C30 (its REMAINING GAP "name matching"); the shape is a gate that resolves names by text.

- **Defect.** `tools/proof_callers.py` counted a proof fn as called when its bare name was followed by `(` anywhere outside a
  body of that name, in any crate. With `lemma_x` in modules `a` and `b` and a call of `a::lemma_x` only, `b::lemma_x` passed. The list
  had the same flaw: a key `crate::name` stood for every fn of that name in the crate. req6-lift met it when a new lemma of
  theirs passed uncalled and they renamed it.
- **Extent.** On the tree the old gate passed (6464 names, 100 listed). Resolved, there are 6652 proof fns and 123 more had no
  caller the text settles: some were called on a receiver whose type the text did not give (the call now names the type), most had none.
- **Escape.** The RCA that added the gate (`2026-12-08-lemma-stale-premise.md`) wrote the limit down and parked it in
  sc-proof-uncalled as text, with no demo of the wrong pass. The gate printed `ok` with a count of names, not of fns, so nothing
  showed that fns were merged.
- **Fix.** `tools/rust_names.py` resolves a call to its definition: module tree, block and module `use` (globs, renames, `pub use`, visibility),
  `Self::`, type paths and aliases, `<T as Tr>::`, trait bounds, receivers with a written type, `via`, `broadcast use`. A call it cannot
  settle counts for nothing and is printed with the finding. A call inside a macro it does not read is unsettled; a file no `mod` reaches and a `proof fn`
  inside a macro fail. A lemma only its own recursion calls is uncalled. A list key that names two fns fails.
- **The lemmas.** Deleted as redundant: the `*_run_concat` family and `lemma_names_canonical` (tls, h3: the exec code keeps its state
  equal to `*_run` of all bytes so far), vest trait lemmas of `QuicVarInt` that `theorem_serialize_matches_rfc` now gets from the
  format's own theorems, and unused helpers in ctcore, ctmir, h3 and quic. Called: `RecoveryApi::lemma_wf`, by `RecSpaces::lemma_wf`. Listed: `quic::api::p10a::AdmissionApi::lemma_wf` and `quic::theorem_tp`.
- **Other gates that key on bare names.**

| tool | finding | now |
|---|---|---|
| requirements.py | `proved:F` passed if any fn `F` had an ensures | two such fns: fails |
| citations.py `closes` | a short key covered two close-code fns of one name | needs the module |
| mutants.py `allowed` | one row covered two allowed predicates of one name | two: fails |
| sc_rel.py | took the first fn of the name | two: fails |
| sc_conn_view.py | took one spec fn of the name in the transcribed closure | two: fails |
| carryovers.py | `fn:`/`test:` evidence matches any fn of the name; three closed rows are ambiguous | open: `cl-carryover-bare-fn` |
| cost_charge.py | callees matched by name | open already: cat-C15-semantic-cost |
| rfc_quantity.py | method calls resolved by name | open already: sc-rfcq-resolve |
| citations.py `cite`, acceptance.py, tls_twin.py | work per site or per file | not affected |

  In the five fixed tools no collision in the tree today failed the new check.
- **Evidence.** The fixture above: the old script exits 0 ("2 proof fns, 1 listed uncalled"), the new one exits 1 naming
  `d::b::lemma_x`. `scripts/gate-demos.sh` holds it, one passing fixture with each supported way of naming a fn, a failing one per unsettled
  form, and a duplicate-name case for each of the five tools. An early version of the resolver was compared with Verus's own name resolution
  (VIR logs of 11 crates): each lemma it called "called" had a caller there, a `via` or a `broadcast use`. That reading of the logs
  was incomplete and was not repeated on the final version, so it supports the resolver and does not prove it.
- **Runs.** `scripts/rlimit-seeds.sh CRATE 5` and `scripts/quick.sh CRATE` exit 0 for each crate touched, at e7ccc6f9 for ctmir and at 2857bc66
  for the rest (their crates and dependencies are the same in both). Max rlimit over the seeds: wire 679159, ctcore 2367995, ctmir 6875229,
  tls 6011901, h3 7199635, quic 7358602, quictls 7810713. ctmir failed at 2857bc66 (`front::run` 8560871, seed 2, not this branch's
  code); 827b99cb, merged in e7ccc6f9, split it.
- **Limits.** The gate stays an unproved script over text. `#[cfg]` is not read; a caller under `#[cfg(test)]` or itself uncalled
  counts; `*_rejects` is exempt by name; proof-method names of vstd and vest_lib come from `tools/outside-proof-methods.txt`, read at the
  versions Cargo.lock pins (another version fails).
