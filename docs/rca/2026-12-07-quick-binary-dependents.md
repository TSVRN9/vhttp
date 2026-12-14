# quick.sh ran ct-binary only for crypto changes, not for its dependents' (2026-12-07, coordinator at the SH-LOAD merge)

Status: fixed on phase-sc-int (this commit).

- **Defect**:
  - `scripts/ct-binary.sh` digests crypto's object code and, in its `U` block, every crypto function each workspace
    dependent (quic, quictls, shell, tls) calls. A dependent's source change can add or drop a `U` line with no change
    to crypto.
  - `tools/quick.py`'s scope added `binary` only when crypto itself was in the changed set (or a ct-binary file
    changed). So a quic change that adds a call into crypto ran no ct-binary.
  - Instance: VN-B (618bdaff, sc-vn-builder) made `quic::stateless` call `crypto::bytes::copy_at`. The VN-B merge into
    phase-sc (33d53d94) ran quick.sh's gates, which skipped ct-binary, and phase-sc carried a red ct-binary
    (`> U quic crypto::bytes::copy_at`) through four merges until the SH-LOAD merge ran it by hand.
- **Escape**: the scope rule was written from ct-binary's name ("crypto's binary"), not from what it reads. verify.sh
  runs ct-binary unconditionally, so main was never at risk; only the dev gate failed open.
- **Class**: C4 GATE FAIL-OPEN (a gate skipped on a change its tool reads). It is the same shape as
  docs/rca/2026-12-07-quick-ct-set-drift.md (ct-check's crate set).
- **Catch**:
  - `binary` is now added when the changed set reaches crypto or any crate with a direct normal dependency on crypto,
    derived from cargo metadata's graph rather than a list.
  - `quick.py selftest` pins a quic change and an h3 change (which reaches quic) to `binary`. Both fail under the old
    rule.
  - Residual, open with the C4 row: quick.py's other triggers are still hand-written per tool. A gate that derives each
    tool's trigger from the inputs the tool reads is not built.
- **Evidence**: ct-binary in wt-sc-int at the SH-LOAD merge printed `> U quic crypto::bytes::copy_at` and failed;
  `git log -S copy_at 4d56a597..HEAD -- crates/quic` names 618bdaff.
