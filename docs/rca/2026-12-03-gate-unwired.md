# The input-cost gate ran in no gate runner and broke unseen (phase sc, found at the wave-2 integration)

Status: the gate is retired (coordinator, 2026-12-03). The class is caught by `scripts/gates-wired.sh` (quick.sh,
verify.sh). C4.

- **Defect**:
  - `scripts/input-cost.sh` and `tools/input_cost.py` (9b4 D2) came into phase-sc with the 9b4 merge on 2026-11-23.
    TRUSTED.md said it was "run by no gate yet".
  - Task 16 (1d016dd) renamed the binary's MIR dump to `mir-server-bin.json`. The script still checked for
    `bin/mir-server.json`, so it stopped at its own file check.
  - With the name fixed (tried at the T11 merge), its walk failed closed in a dozen ways: 17 workspace instances
    without a body, 15 unclassified std keys, about 60 stale ledger lines. The tool no longer read the tree Task 16
    builds.
  - Nothing showed this, because nothing ran it.
- **Escape**:
  - A gate wired into neither quick.sh nor verify.sh is checked by nobody. Its own demos
    (`scripts/input-cost-demos.sh`) were not run either.
  - The TRUSTED.md row recorded that it was unwired. Nothing compared that record with the tree.
- **Class**: C4 GATE-FAIL-OPEN, in the form "a gate that runs nowhere", which passes nothing and fails nothing.
- **Catch**:
  - `scripts/gates-wired.sh` (tools/gates_wired.py) runs in quick.sh and verify.sh. Every `scripts/*.sh`,
    `scripts/*.py` and `tools/*.py` must be reached from quick.sh or verify.sh, directly or through scripts they run.
    Otherwise it must be a line of `tools/gates-unwired.txt` saying what it is instead (a generator or a hand tool).
  - A listed file that is reached, or that is gone, also fails, so the list cannot go stale.
  - Demos in gate-demos.sh ("gates-wired") cover each case.
  - It is an unproved script (catch rank: a fail-closed script).
- **Resolution of the gate itself.** Retired, with its ledgers (`input-cost-open`, `input-loops`, `input-cost-std`,
  `input-cost-wrappers`, `input-roots`), its scripts and its demo fixture. Per-call input cost is carried by the proved
  Budget (Task 17) and ctmir's relative bound. Carryover `sc-input-cost-retired` holds that work.
