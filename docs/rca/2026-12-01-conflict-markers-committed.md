# A merge committed unresolved conflict markers into TRUSTED.md, and every gate passed (phase sc, Task 16)

Status: fixed in 18b73d8 (fd6-feature-cfg). The class is caught by the verified crate `textgate` (`scripts/textgate.sh`, run by
quick.sh and verify.sh), which replaced the script described under Catch (cat-C21, closed). C21.

- **Defect**:
  - Lane merge b8ae403 on phase-sc-fd6 ("Merge 9af5d84 (lane A: ..) into lane C") left a conflict unresolved in
    TRUSTED.md and committed it. Three rows were in each side of a `<<<<<<< HEAD` / `=======` / `>>>>>>> 9af5d84` block:
    CT semantics, Compiler and CPU, and Cost model.
  - The file then held both versions of each row. One copy of the CT semantics row was stale: it lacked the
    `parent_kind` and marker-crate text. Two copies of the other two rows disagreed on whether the shipped build is the
    analysed build and on `--cfg ct_check`.
  - TRUSTED.md is where the claim's premises and open trust items are stated (rule 3). The file contradicted itself
    on three of them.
  - Commits f6f31ae and 4bbb3d8 carried the markers forward. The first merge attempt into phase-sc saw only the
    duplicate row. The fd6-feature-cfg task found the markers while editing the file, and 18b73d8 resolved them.
- **Escape**:
  - A conflict marker in a Rust source fails the compile, and in a script it fails `bash -n` or the run. TRUSTED.md is
    prose. Its gates read only the rows they need:
    - carryovers.sh reads the removal cells;
    - the declassify gate reads the ct-declassify rows;
    - the escape gate reads the escape rows.
  - The marker lines and the duplicated rows matched none of those row forms, and nothing read the file as a whole.
  - quick.sh passed 28 of 28 gates across the three commits.
  - The merge was committed with `git commit` after the conflict, with no conflicted-path check. Git accepts the
    commit once the path is staged.
- **Class**: new, C21 MERGE RESIDUE. A merge commits git's conflict markers into a tracked file whose gates do not
  parse it whole: docs, TSV and txt pins, fixtures, any text a gate reads by pattern. It is close to C4 (a gate that
  passes input it did not read) and to C2 (stale text). It gets its own class because the catch is independent of any
  one file's gate.
- **Catch**:
  - What it checks: `scripts/conflict-markers.sh [ROOT]` runs `git grep` over every tracked file. It fails on any line
    that starts with git's `<<<<<<< `, `||||||| ` (diff3 base) or `>>>>>>> ` marker, or that is `=======` alone (a
    trailing CR counts).
  - Where it runs: quick.sh runs it as a step. verify.sh runs it right after `cargo metadata --locked`, before any long
    gate.
  - Fail-closed: the gate passes only on git grep's "no match" (exit 1) over a non-empty file list. An empty list, or
    git failing (exit 2, not a repository), is a failure.
  - Exemptions: no file is exempt. No tracked file holds such a line. The gate demos build their conflicted files at
    run time in a throwaway repository, and this file and the catalog only quote markers mid-line.
  - Why a script and not a higher catch (README order):
    - The property is about the bytes of tracked files, which Verus code does not read.
    - A verified checker that reads git's file list and the file bytes through a channel already in the trusted base
      is the class's closure (rule 4). Carryover cat-C21 tracks it, owned by phase 12, alongside cat-C19's verified
      checker.
    - Until then the gate is an unproved script and carries no guarantee by rules 3 and 4. It catches new instances.
- **Evidence**:
  - Gate demos (`scripts/gate-demos.sh`, "conflict-markers"):
    - a clean throwaway repo passes;
    - a real conflicted merge committed with diff3 style fails, and names the file;
    - a lone `=======` fails;
    - a CRLF `=======` fails;
    - a `========` line (8 characters, a Markdown setext rule) passes;
    - a ROOT that is not a repository fails closed.
  - Run on b8ae403's tree, the gate fails on TRUSTED.md's three marker lines.
- **Replacement** (cat-C21, phase-cl-textgate): `textgate::gate::run` returns `Ok` exactly when `gate_ok` holds, proved in
  Verus.
  - It reads git's index file itself (`index::idx_entries_ok`), so the names the script hands over must be the whole tracked
    list, and it refuses every line `marks::conflict_at` describes.
  - The bytes come through `os::inputs`, the adapter's reader of arguments and the files they name (TRUSTED.md).
    `os::inputs` turns a failed read into an empty file, so an empty file is refused unless the index records the empty
    blob for it.
  - `scripts/conflict-markers.sh` is now an alias that runs `scripts/textgate.sh`.
- **Again, 2026-12-24** (phase-cl-memturn, before any merge): a script that resolved conflicts by a regular expression took a row that quotes the marker for a
  marker, dropped a row and left a marker line, and the commit was pushed with only the inner loop run. The gates refused the branch as they should
  (`textgate`, then `ratchet_walk.py` on the history). What changes: an append-only table is taken from the base and its new rows added to it, never
  resolved in the text, and `scripts/carryovers.sh` runs before a commit that touches it.
