# cl-opencost: rule 7 breaches (stopped 2026-12-28 at the usage limit)

## Done (module checks only; last `Ready:` 412164ee0)
- Cost factors lowered: `c_conn_byte` 0x4_0000 to 0x1_6000, `c_conn_call` to 0x2_2000, `c_h3s_byte` 0x10_0000 to
  0x6_C000, `c_h3s_unit` 0x80_0000 to 0x2E_0000, `c_qs_byte` 0x200_0000 to 0x97_0000, `c_turn_byte` 0x800_0000 to
  0x99_0000. Row cost-turn-constant (widened) says what is left.
- High-water mark, groundwork only: a fresh stream's parts are one value (`fresh` specs, a `ByteQueue` of capacity 0
  holds no `Vec`); the tree of unbuilt IDs is in docs/wip/opencost-gaps.patch (not in the tree: nothing calls it yet).

## Left
- **The `open_to_b` breach is open** (row cl-opencost). Plan: docs/wip/opencost-hwm.md.
- A turn can still do quadratic work: `c_turn_unit` (2^47) is untouched and dominates, and events and fixed AEAD work
  are still charged by the byte (phase-cl-costmaster splits them).
- Not run: whole crates, seeds 1-4 of most changed modules, cargo test, the cheap gates, ct-check, ct-binary
  (`ByteQueue`'s code changed). Run these before a merge.

## Next step
docs/wip/opencost-hwm.md, "Not done" first item: `EntryMap` holds the unbuilt IDs beside the built entries (apply
opencost-gaps.patch with it), and an entry is built on first use. Prove the two risks there first: a late build's ticks
fit the existing constants, and no ack or loss on an unbuilt stream builds one (`frame_ask()` has no room).
