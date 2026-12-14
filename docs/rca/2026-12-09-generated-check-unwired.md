# Generated files hand-edited while their generators' checks ran in no gate (found 2026-12-09 by TLS-IMPL)

- **Defect**: two generated files differed from what their generators write.
  - `crates/tls/src/flight_s.rs`: the budget-less twins `tools/tls_twin.py` writes from the budgeted masters. KX-COST
    (5e91849e) changed three masters' call sites (`p256_public_key`, `p256_ecdh` and `sign_cv` now return their work)
    and edited the twins by hand to `match f(..).0` instead of regenerating them. `tls_twin.py --check` failed on the
    base tree.
  - `crates/h3/src/qpack/static_table.rs`: FD-2 (136a2723) put `StaticMatch`'s derives behind `test-support` by hand;
    `scripts/gen_tables.py` still wrote the unconditional derive, so regenerating the tables would have undone FD-2.
- **Wrong spec this let through**: none. The twins carry their own ensures and Verus verifies them as written; the
  generator's output (the masters' let-bindings and their proof blocks, the budget lines dropped) verifies as well.
  The static-table edit touches a derive only. The class is still open-ended: `static_table.rs` is the QPACK static
  table spec (RFC 9204 Appendix A), and a hand edit of an entry would change the claim's statement with no Verus
  failure (only the h3 test `static_table.rs`, which reparses the RFC text, would notice).
- **Escape**: four generators had a check or none, and nothing ran it.
  - `tools/tls_twin.py --check` and `scripts/gen_p256_group.py --check` existed and were in no gate:
    `tools/gates-unwired.txt` listed both as generators "whose output is verified by Verus". That reason covers
    soundness. It does not cover drift: a hand edit verifies, then the next regeneration undoes it or fails.
  - `scripts/gen_tables.py` and `scripts/gen_static_sum.py` had no check mode at all.
  - `sc_conn_view.py` and `sc_rel.py` had been wired after the same class struck there (C4,
    docs/rca/2026-12-07-sc-rel-stale.md). The generators outside quic, h3 and quictls's api_spec were not swept then.
- **Class**: C4 (gate fail-open: a generated file with no check in the gate set).
- **Catch**:
  - The `flight_s.rs` twins are regenerated (b8b007a6). The generator needed no change; its output is now the tree's.
    `gen_tables.py` writes the `cfg_attr` derive.
  - `gen_tables.py` and `gen_static_sum.py` gained `--check` (regenerate in memory, compare, write nothing).
    `tls_twin.py` with no FILE finds every `crates/*/src` file with a master or a twin block, so a new master file is
    checked without a gate edit, and a twin block left without its master fails.
  - All four checks run in quick.sh (`tls-twin`, `gen-tables`, `gen-static-sum`, `gen-p256`), verify.sh and cheapgates.
    Their lines in `tools/gates-unwired.txt` are deleted, so `gates_wired.py` now fails if a later edit unwires one.
  - gate-demos.sh: each tree passes. A hand-edited twin, a master edited without regenerating, a twin with no master,
    a hand-edited static table, a hand-edited summary and a hand-edited P-256 constant file each fail.
  - Sweep: every generator under `tools/` and `scripts/` is wired now, apart from `scripts/p256_pratt_factor.py`
    (its JSON is a Pratt certificate set that Verus checks entry by entry, so a hand edit cannot pass) and
    `scripts/rsa-keygen.py` (it writes no tree file).
  - No guarantee rests on these checks (rule 4). They keep the generators the source of their outputs, so a regeneration
    can neither undo a fix nor bring in an unreviewed change. Soundness still comes from Verus on the outputs, and the
    static table still rests on the premise that the specs state the claim.
