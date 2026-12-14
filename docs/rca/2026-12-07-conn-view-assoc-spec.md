# sc_conn_view could not bridge an associated spec fn, and QT-2's branch never ran it (2026-12-07, coordinator at the QT-2 merge)

Status: fixed on phase-sc-int (this commit).

- **Defect**:
  - QT-2 (phase-sc-qt2) made `Connection::complete_close_ok(old, new, alpn)`, an associated spec fn of
    `impl Connection` with no `self` called as `Self::complete_close_ok`, the forward clause of `on_handshake_complete`.
  - `tools/sc_conn_view.py`'s `conn_paths` recorded only module-level spec fns, so `--check` stopped with
    `KeyError: 'complete_close_ok'` in `bridge_file`. It failed closed: nothing was accepted, but the branch was red.
  - Because the check never completed, the generated ConnApi files (`conn_step.rs`, `conn_vocab.rs`, its `unfold.rs`,
    `conn/bridge.rs`) were not regenerated with QT-2's new ensures. The ConnApi interface lagged the impl's ensures.
- **Escape**:
  - The agents' gate set is `vcache` (Verus) plus `~/.cache/vgate/cheapgates`. The conn-view check runs only in
    quick.sh (step conn-view) and verify.sh, and QT-2's brief did not list it.
  - QT-2's own gates all passed. The crash surfaced only when the coordinator ran the check at the merge.
- **Class**: C4 GATE FAIL-OPEN, as a dev gate set that omits a check quick.sh and verify.sh run. Same shape as
  docs/rca/2026-12-07-quick-ct-set-drift.md and docs/rca/2026-12-07-quick-binary-dependents.md.
- **Catch**:
  - The instance: `complete_close_ok` is now a module-level free spec fn of `conn` (mod.rs), the generator's
    convention for spec helpers a ConnApi ensures names. Its body is unchanged; callers drop `Self::`. The generator
    then emits its vocabulary twin `v_complete_close_ok`, the unfold lemma and the bridge lemma.
  - The generator still fails closed (a `KeyError`) on an associated spec fn named in a ConnApi ensures. Teaching it
    associated fns needs both `conn_paths` and the vocabulary transcription; the first alone produced a `Self::` call in
    `conn_step.rs` that does not compile. Not done: fail-closed is safe.
  - `cheapgates` runs `sc_conn_view.py --check`. It is a local dev tool, not tracked; verify.sh stays the gate. It fails
    on phase-sc-qt2 at 2171e3c9 (`conn-view: FAIL`).
  - Residual, open with the C4 row: cheapgates is still a hand-kept subset of quick.sh's non-Verus steps.
- **Evidence**: `python3 -I tools/sc_conn_view.py --check crates/quic/src/conn crates/quic/src/api_spec` in
  wt-sc-qt2 (2171e3c9) and in wt-sc-int's QT-2 merge: `KeyError: 'complete_close_ok'` at `bridge_file`. After the fix,
  the regenerated `conn_step.rs` adds `v_complete_close_ok` and the clauses `v_read_same` and `v_hs_known_same`, plus
  peer_tp_known on `on_handshake_complete`.
