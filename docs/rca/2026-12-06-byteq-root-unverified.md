# byteq's `root` feature shipped while no Verus run verified it (phase sc, SC-2)

Status: fixed on phase-sc-e9r. Class C22 DUAL-BUILD DIVERGENCE (a verified configuration diverging from the shipped one).

- **Defect**:
  - `crates/shell/Cargo.toml` depends on byteq with `features = ["root"]`, which enables `byteq::budget::mint`
    (`#[cfg(feature = "root")]`). The shipped build therefore compiles `mint`.
  - Every Verus invocation in scripts/ (`cargo verus focus` in quick.sh, rlimit-gate.sh, rlimit-seeds.sh, mutants.sh,
    rfcq-shadow.sh) verified byteq with no feature flag. `mint` was never in a verified build: shipped, unverified.
- **Escape**:
  - SC-2 enabled the feature in shell's Cargo.toml and changed no runner. ct-check.sh's own comment said the byteq
    `root` "must change both together"; nothing enforced it.
  - Verus reported no error: a cfg'd-out fn is not a failure of anything it checks.
  - E9's real-tree block did see it (`ct-front: e9: Features: a Verus-configuration compile and the shipped compile of
    this crate pass different feature values: byteq`), but only in ct-check.sh, which the per-task dev loop does not run.
- **Class**: C22. The verified build and the shipped build are two compilations of one source, here differing in cargo
  features rather than in `cfg(verus_keep_ghost)`.
- **Fix**:
  - tools/verus-features.txt is the one table of per-crate cargo features Verus passes (`byteq root`).
  - scripts/verus-features.sh CRATE prints the flags; it fails closed on a missing or malformed table or a non-crate.
  - Every `cargo verus focus` in scripts/ passes `$vf` from it, and ct-lib.sh's `vrun` (E9's Verus-configuration record)
    takes the same table with the `@table` argument. Dependents keep type-checking byteq as cargo resolves it.
- **Catch**:
  - E9 (`ct-check.sh`: the Features check, with its `fe x none` / `fe none x` witnesses) is the checker of record.
  - gate-demos.sh: `verus-features.sh --check` fails if any runner's `cargo verus focus` drops `$vf` (one demo per
    runner), and the table fails closed (missing table, bad line).
- **State of E9 after the fix**: ct-check's shipped build is `-p server`, whose graph does not yet contain shell or os,
  so its byteq has no `root`; every Verus-configuration record of byteq now has it (the table), so E9's real-tree
  `Features: .. byteq` check stays red until the shipped build includes shell (server depending on it). That is the
  correct end state: the divergence it reports is then real, and closing it needs the shipped build to match.
- **Evidence**: `vcache quick byteq` now lists `byteq::budget::mint` among the verified fns (rlimit 627); seeds
  byteq 3 pass (see F-E9R-report.md for the ct-check run).
