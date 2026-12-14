# A taint.txt reason said a closed gap was open (2026-12-08, CT-PROVE)

- **Defect**: tools/ct-driver/taint.txt excluded `shell::load::b64::b64` and `shell::load::pem::pem` with the reason "the
  PEM/base64 decode of the key file, on secret characters: not constant time (b64::val branches on each character's
  range); carryover sc-load-pem-ct", under a section header calling it "the known gap". SH-COST (a9e7f344) made the decode
  constant time, made `b64_pads` and `b64_dec` CT roots and closed sc-load-pem-ct, but left both reasons. The exclusions
  themselves still held (the taint run needs both excluded for another reason: each branches on an accept bit it gets beside
  secret bytes), so no check failed; the reasons claimed a gap that no longer existed and hid the real one.
- **Escape**: an exclusion's reason is free text read by no gate. `tools/carryovers.py` fails a comment that cites a closed
  row only in `crates/*/src/**.rs`, and `tools/comment_gate.py` looks for deferral phrases, not for closed ids; neither read
  the CT driver's lists, so a reason citing a row stayed when the row closed.
- **Class**: C29 GAP RECORDED IN PROSE (the prose outlived the gap it tracked).
- **Catch**: `tools/carryovers.py` (run by scripts/carryovers.sh, so by quick.sh, verify.sh and cheapgates) now also reads
  the `#` text of every tracked `tools/ct-driver/*.txt` line and fails a citation of a missing or closed row, as for crates
  comments. Gate demo: scripts/gate-demos.sh "carryovers: a CT driver reason citing a closed carryover id". The `b64`
  and `pem` reasons now say why they stay (each branches on `b64_dec`'s accept bit, which comes beside the secret bytes), and
  CT-PROVE's `needless-exclude` check fails any exclusion whose fn the taint run can follow.
- **Evidence**: on 9e441af4's taint.txt, `scripts/carryovers.sh .` fails with "tools/ct-driver/taint.txt:47 cites
  carryover sc-load-pem-ct, a closed row"; on this branch's it passes.
