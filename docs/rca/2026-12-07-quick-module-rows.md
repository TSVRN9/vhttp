# quick.sh CRATE/MOD fails on a clean run of an impl-only module

- **Defect**: `scripts/quick.sh quic/streams::recv` fails with "no results object verified quic::streams::recv::*" on
  a run that verified 19 fns with 0 errors. `tools/quick.py check` accepts a module run only if some row's function
  name starts with `CRATE::MOD::`. Verus names a method by its impl's type path, not by the file module that holds
  the impl. `crates/quic/src/streams/recv.rs` holds only `impl Streams` blocks, so all its rows are named
  `quic::streams::Streams::f`, and none matches. The same holds for every streams submodule (acked, send, poll, map)
  and for every conn submodule made of `impl Connection` blocks. Found by QS-4 (2026-12-07). Not fixed: tools/quick.py
  is shared and QS-4 does not own it.
- **Escape**: the gate-demos fixtures for `quick.py check` (scripts/gate-demos.sh, "quick.py check: ...") use only free
  fns (`demo::acc::demo`), so a method row never appeared. The demo "only another module's rows (listed)" pins the
  prefix rule as intended behaviour. That rule cannot tell a method of the target module apart from a fn of another
  module.
- **Class**: C-new, "a gate keyed on a name form the producer does not guarantee". The check assumes that Verus's row
  name carries the file module. Its sibling instances are any tool that maps Verus rows to files by path prefix
  (tools/rl.py's and tools/mutants.py's row matching should be audited for it).
- **Catch (proposed, for the tool's owner)**:
  - Key module membership on something the producer guarantees. One option is the module list Verus itself prints for
    `--verify-only-module` (`smt-run-module-times[].module`, which names the file module: `streams::recv`). Another is
    a source-span lookup. The fn-name prefix should not be the key.
  - Add a gate demo whose row is a method (`demo::T::f` in module `acc`) and must pass, beside the existing
    "another module" demo, which must still fail.
- **Evidence**: target/quick/quic.streams__recv.json of QS-4's run: `verification-results` has success true, verified
  19, errors 0. quick.sh's verdict was the failure above. Workaround used: ~/.cache/qs4/mq.sh reads the JSON
  directly.
