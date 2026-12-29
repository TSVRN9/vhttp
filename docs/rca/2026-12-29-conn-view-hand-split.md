# A step relation split by hand in a generated file

`scripts/prepush.sh`'s `sc_conn_view.py --check` was red on the gone line (at `fb07b68b5` and after) and green on `phase-srv-int`.

**Cause.** The line added a `path` to `Connection::on_reset_candidate` and three clauses that read it. To keep the path out of
`conn_step_on_reset_candidate`, which some sixty step relations of quictls name, the generated files were edited by hand: the clauses went into a
second spec, `conn_reset_at`. The generator writes one relation per exec ensures, so `--check` no longer matched. The check runs in `prepush.sh`,
not in `quick.sh`, so a branch handed over on quick runs did not see it.

**Fix.** The generator knows the split (`SPLIT` in `tools/sc_conn_view.py`): it emits both specs from the one exec ensures, and the generated
`lemma_step_on_reset_candidate` ensures both, so every conjunct is still checked against the code. It refuses a split that finds no conjunct.
Never edit a generated file: teach the generator.
