# The cost-charge demo's copy missed a twin exemption's target file (found 2026-12-08, QC6-CUT6)

- **Defect**:
  - QC6-CUT5 (fb20554c) added a `TWIN_OTHER` exemption to tools/cost_charge.py: `rec_room`'s `send_room` call is
    `Recovery::send_room` in crates/quic/src/recovery/state/mod.rs, a fn with no budgeted twin. The gate reads that
    target file to check it.
  - scripts/gate-demos.sh runs the gate on a copy of a fixed list of files (`cfresh`). recovery/state/mod.rs was not
    on it, so "cost-charge: an unchanged copy" failed (cannot read its target file) and gate-demos.sh failed.
- **Escape**:
  - The exemption was added in a WIP commit whose branch reached gate-demos.sh only at QC6-CUT6's final gates; the
    cheap gates run cost-charge on the real tree, where the file exists.
  - The demo's copy list was written by hand for the files the gate read then; the exemption table can name any file,
    and nothing tied the two.
- **Class**: C4 (gates: a demo fixture out of step with the gate's inputs). Same kind as KX-COST's ct-structure demos: a demo's
  hand-kept copy of the tree misses a file the gate reads after a change elsewhere.
- **Catch** (by construction): `cfresh` now copies every `TWIN_OTHER` target file, read from tools/cost_charge.py
  itself, so a new exemption's target is in the copy whatever directory it is in. A target outside the copy can no
  longer be added without the demo copying it. gate-demos.sh (verify.sh) runs the demo.
