# A merge pushed that Verus could not compile (2026-12-29)

- **Defect**: a conflict resolution in `act_ok.rs` kept one side's `sent_left`, which calls `packet_left`, while the other side had removed that
  definition (no conflict there, so git took the removal). The merge was pushed, and `shell` did not compile under Verus.
- **How it escaped**: the merge was checked with `cargo check`, which does not see spec and proof code. The first Verus run found it.
- **Class**: ghost code a plain build never reads (as `2026-12-03-ghost-only-imports.md`, the other way round). A merge is built with Verus
  (`scripts/quick.sh`) before it is pushed.
