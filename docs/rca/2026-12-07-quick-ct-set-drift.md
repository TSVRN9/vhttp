# quick.sh skipped ct-check for changes to tls, quictls, os and server

- **Defect**: `tools/quick.py` decides whether a dev run includes `scripts/ct-check.sh` from its own list of the crates
  ct-check reads (`CT`). The list held byteq, crypto, wire, h3, quic (and since SH-CT shell) plus ctcore and ctmir, but
  ct-check also dumps tls, quictls, os and server: E9 reads every shipped crate (`scripts/ct-lib.sh` `shipped_crates`),
  and tls and quictls hold glue CT roots (the key schedule, `ct_eq32`, `packet_keys`, `initial_keys`). A change to one
  of those four crates alone gave a quick run with no ct-check. Fixed by reading the set from `ct-lib.sh`'s
  `shipped_crates` line (failing when the line is missing) plus ctcore and ctmir.
- **Escape**: the list was written when ct-check read only crypto's roots and was extended by hand as roots were added
  (9t3's glue roots, E9 in Task 16) without a link to the list ct-check itself uses; the scope selftest pinned the stale
  answer (`quictls/src/server/mod.rs` gave no `ct`). Found by SH-CT (2026-12-07) when it added shell. `verify.sh` runs
  ct-check in full, so no merge to main skipped it; dev runs and task agents' quick gates did.
- **Class**: C4 GATE FAIL-OPEN (a gate's scope list drifted from what the checked tool reads).
- **Catch**: the set is derived from the one list ct-check's dumps are built from, so they cannot drift; `quick.py
  selftest` pins a tls-only and a quictls-only change to include `ct`.
