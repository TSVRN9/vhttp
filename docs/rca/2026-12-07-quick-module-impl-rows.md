# RCA: `quick.sh CRATE/MOD` can never pass a module that holds only impl methods (found by QC-6a1)

Status: open, with a proposed fix. tools/quick.py and the gate demos that pin its message are shared, so the
coordinator decides.

- **Defect.**
  - When a target names a module (`--verify-only-module`), `tools/quick.py` accepts the result only if a
    verified row starts with `CRATE::MOD::`.
  - Verus names an impl method by the impl's type path, not the module that holds it. Every row of
    `quic/conn::accept` is `quic::conn::Connection::accept`, `accept_b`, `accept_body` or `with_rs`, and none of them
    starts with `quic::conn::accept::`.
  - So the check fails on a run Verus passed: "no results object verified quic::conn::accept::* ... its rows:
    quic::conn::Connection::accept ...". The same holds for a `CRATE/MOD/FN` target. There the wanted name,
    `quic::conn::accept::Connection::with_rs`, is never a row.
  - The failure also stops quick.sh's later targets. In QC-6a1's run, `quic/pipeline` was never reached behind
    `quic/conn::accept`.
- **Escape.**
  - The gate demos in scripts/gate-demos.sh ("quick.py check: nothing verified", "only another module's rows")
    use free fns, whose rows carry the module path.
  - No demo has a module whose fns are all methods of an impl whose type lives elsewhere. Most conn submodules are
    like that (`impl Connection` split across files, design rule 15).
- **Class.**
  - A gate that rejects a valid input. It fails closed, so nothing is wrongly vouched for.
  - It blocks the dev loop, and with quick.sh's per-target stop it hides the targets after it. That makes it the
    nearest kin of C19 (a failing step masks the rest).
  - New candidate class: TARGET NAMING MISMATCH. The coordinator places it in catalog.md.
- **Catch (proposed).**
  - quick.py accepts a module target's run when its result object is clean and verified >= 1. A
    `--verify-only-module` run verifies only that module, so its non-dependency rows are the module's whatever their
    path.
  - For a `MOD/FN` target, the wanted row is matched on its last path segments (`Type::fn`), not on `CRATE::MOD::`.
  - A gate demo with an impl-only module (e.g. `demo::acc` holding `impl Demo { fn f() }` while `Demo` is declared in
    `demo`) fixes the behaviour in place.
- **Evidence.** `target/quick/quic.conn__accept.json` from QC-6a1 has verification-results
  `{success: true, verified: 4, errors: 0}`, and the quick.sh line for the same run reads "quick: verus quic/conn::accept failed".
- **Workaround used.** I read the JSON's verification-results directly, then verified the whole crate
  (`quick.sh quic`, `vcache seeds quic 3`), which has no row filter.
