# The narrowed alias rule skipped a free Vec's buffer pointer (2026-12-08, CT-PROVE2, before merge)

- **Defect**: CT-PROVE2 narrowed the taint run's alias rule (crates/ctmir/src/taint.rs `alias_ok`) to the base locals a
  rvalue borrows or whose type is not `ty_free`, on the premise "a free value holds no pointer, so a copy of it reaches
  nothing". `ty_free` takes a `Vec` of free elements as a value, so a `Vec<u8>` local is free while its buffer pointer is
  not: in `to_vec`, `_12 = copy _0.0.0.0.0` reads the new Vec's pointer, `copy_nonoverlapping` writes the secret bytes
  through it, and the rule tainted `_12` but not `_0`, so `to_vec`'s result carried no taint and a caller's branch on a
  byte of the copy passed. `cno_closed`'s back rule had the same premise for `src` and `dst`. Branch commit fe88bb2b; it
  never reached phase-sc.
- **Escape**: the premise was prose in a doc comment; the proof checks the exec pass against `alias_ok`, not `alias_ok`
  against memory, and the shipped dumps still passed (the rule freed one drop glue it should not have). Found by the gate
  demo written for the new rule ("a secret copied by copy_nonoverlapping then branched on").
- **Class**: C12 TRUSTED SEMANTICS / TRANSLATOR UNFAITHFUL (a rule's premise about the MIR it reads was false).
- **Catch**: `alias_ok` and `cno_closed` now skip a free base local only when the rvalue reads it whole (`rv_proj`,
  `op_proj`): any read of a part (a field, an element, through a pointer) is followed, so the rule no longer rests on what a
  free type's parts hold; the remaining premise (a whole free value copied into a non-free place reaches nothing a write
  through it may land in: a `Vec` moves, and a shared borrow is read-only outside an `UnsafeCell`, which is not free) is
  stated at `alias_ok`. Gate demo: scripts/gate-demos.sh "taint: a secret copied by copy_nonoverlapping, then branched on".
  The drop glue of `Option<(Vec<u8>, Option<Vec<u8>>)>` is excluded again (pin 45).
