# A seed run's refusal printed before its report

**Defect.** Three crates were over the budget on some seed (loader `lay_rsa` 10,149,266, quic `lemma_sat_open_pumped`
9,330,328, ctmir `front::run` 8,344,849) and the log of their runs did not show it. It kept the last 8 lines of
`scripts/rlimit-seeds.sh CRATE 5 2>&1`. `tools/rlseeds.py` writes its report to stdout and its refusals to stderr: in a pipe or
a file stdout waits in Python's buffer until the program ends and stderr does not, so the refusals came first, above dozens of
report lines.

**Escape.** The source prints the refusals last, and on a terminal they are last. The exit code was right, and the loop
around the script did not write it down. No demo read both streams from one file.

**Class.** C11 (proof-budget fragility) for the three proofs; for the log, a verdict that is not the last thing a checker says.

**Catch.** `rlseeds.py` flushes the report before it refuses. Not caught by a gate: a loop somebody writes by hand. The skill
branch-handover says what it must record.

**Evidence.** Demo "rlimit-seeds: the refusal comes after the report" (`scripts/gate-demos.sh`) reads the last line of a log of
both streams; without the flush it fails.

The proofs, with no contract changed: `lay_rsa`'s loop carries the opaque `rsa_of`; `front::run` leaves the count of the files to
`wanted` and the `claim` call to `run_claim`; `pem_scan`, `load_end` and `rsa_arith_ok`, over 7,000,000 on one seed, hide what
their lemmas say, or state the memory peak between calls. phase-cl-batch13 had quic's fix.
