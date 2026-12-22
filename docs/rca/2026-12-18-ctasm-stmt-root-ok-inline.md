# CT-ASM statement: `root_ok` did not state `#[inline(never)]`

## Defect

An `asm-root <path> ok` line claims `pipeline::root_ok`. CTASM-R11 makes `#[inline(never)]` part of what an ok root
means: the checked symbol is the only copy of the root's code that ships (with rustc correct). `root_ok` did not
include `inline_never(m, i)`; only `root_absent` did. `pipeline_x::root_line` checked it in exec before deciding, so
every printed line was right, but nothing in the proved claim depended on that check. Removing it would have broken
no proof, and an ok line would then have said nothing about inlined copies. CTASM-ATTACK found it.

## How it escaped

The exec check was written with the R11 retirement of `ct-inline-lint.sh`. The statement was never compared, rule by
rule, against the design's R-list. A guarantee held by exec code alone looks the same as a proved one until the code
changes.

## Class

A design rule enforced in the exec pipeline but absent from the ensures that the report's reader trusts.

## Catch

- `root_ok` now begins with `inline_never(m, i)`, and `pipeline_x::lemma_root_ok` and `ok_root` require it. Dropping
  the exec check now fails the proof of `root_line`.
- Class sweep: each CTASM-R rule that a report line claims has been checked against `root_ok`, `root_absent`, `ct_asm`
  and `entry_ok`. R11 was the only one held in exec alone. R13's site binding (every call to a declassify shim in the
  binary is a vouched `ct-declassify:` site) is held only by the shell gate `scripts/declassify-binary.sh`, and
  TRUSTED.md has no row naming it. That is reported to the coordinator as the next class member.
