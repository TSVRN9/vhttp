# quick.sh CRATE/MOD failed modules whose fns are all impl methods of a type defined elsewhere

- **Defect**: `tools/quick.py check` took a module run's rows to be those named `CRATE::MOD::..`. Verus names an impl method
  by its type's path, not by the module its `impl` block sits in: `quictls::server::QuicServer::pump_backlog_b` is
  written in `quictls/src/server/backlog.rs`. A module whose fns are all such methods (quictls `server/backlog`,
  quic `conn/timers`, quic `recovery/state/*`) therefore "verified nothing" by the check, though Verus passed it. The
  same held for `CRATE/MOD/Type::fn`. Fixed by `is_mine`: under `--verify-only-module` (and `--verify-function`) the
  crate's rows are the target's, so rows are matched by crate, and for one fn by the fn's path suffix; a dependency's
  object names its own crate and still does not count.
- **Escape**: the gate demos' canned output only had rows named by module (`demo::acc::demo`), and one demo pinned the
  wrong model ("only another module's rows" must fail). It failed closed, so nothing unverified passed; three task
  agents (L-PQ, QC-6, and one before) worked around it with whole-crate runs.
- **Class**: C13 CHECKER IDENTITY (a checker keyed by a name form its producer does not use).
- **Catch**: `quick.py selftest`'s row cases (an impl method in a submodule, one fn of it, a dependency's row) and the
  gate demos `quick.py check: an impl method's row, named by its type's path` (module and fn runs pass) and `only
  another crate's rows` (fails), run by `scripts/gate-demos.sh`.
- **Evidence**: before the fix, the new demos fail with `no results object verified demo::acc::*`; after it they pass.
- **Refinement (not applied)**: QS-4 (2026-12-07) proposed matching on the JSON's `smt-run-module-times[].module` field,
  which would tie rows to the module verified rather than the crate; the crate match is sound under
  `--verify-only-module`, so this stays a possible tightening.
