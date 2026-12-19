# Declassify site accounting was outside the proof and undercounted (2026-12-18, CTMIR-A2)

- **Defect**: every `ct::declassify` call is an unproved claim (the value it releases is public), so each one needs a
  TRUSTED.md `ct-declassify:` row. The accounting lived in exec code and scripts only: the checker's report listed sites
  keyed by `file:line` and deduplicated them, so two calls on one source line printed one entry; scripts/ct-check.sh and
  scripts/declassify-gate.sh counted calls by grepping the source for `declassify(`, which misses the turbofish form
  `declassify::<T>(..)`. A call could release a value with no row naming it. No shipped crate had such a call; the attack
  fixture `atk_two_declass_one_line` (two calls, one line) and a turbofish call showed both holes.
- **Escape**: `report_sound` said nothing about declassify; completeness rested on the grep, an unproved script (rule 3),
  and the `file:line` key was chosen for the reader, not as a site identity.
- **Class**: C4 GATE FAIL-OPEN (a gate's scope drifted from what the checked tool reads), and C1 DOC-OVERCLAIM (TRUSTED's
  declassify rows claimed to list every site).
- **Catch**: caught now, in the proof. `report_sound` states, through `root_ok`'s `declass_listed`, that for every fn the
  root reaches (a closure over reached blocks and their callees) every reached MIR block whose terminator calls the
  declassify intrinsic has the line `declassify <fn path> bb<k>` in the report; `line_ok` makes each such line name a
  real site; `decl_once` makes the list free of duplicates. Sites are identified by fn path and MIR basic block, so two
  calls on one line are two entries. A `site <fn path> bb<k> <file:line>` line beside each carries the source position for
  the reader. The stopgap grep (`declassify(\(|::<)`) is gone: scripts/declassify-gate.sh compares the report's
  `declassify` lines one-to-one with TRUSTED.md's `ct-declassify:` rows and reads no source. The attack test
  `two_declassify_on_one_line` runs as a normal test.
- **Evidence**: on f11db2d7 `atk_two_declass_one_line` gave one `declassify ..#1 lib.rs:<line>` line for two calls; it
  gives two `declassify ctattack::fx::atk_two_declass_one_line bb<k>` lines now (`a2_two_declassify_on_one_line`).
  scripts/gate-demos.sh's declassify cases fail on a site with no row, a row with no site, a site listed twice, an old
  `file:line`-keyed line, a row at another position and a missing `site` line. The shipped crypto report holds the same 10
  sites as before, re-keyed in TRUSTED.md.
