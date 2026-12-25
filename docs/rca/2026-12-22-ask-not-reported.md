# Clauses about the bytes asked, over buffers nobody reported (2026-12-22, cl-membound2)

- **Defect**: eight fns that ensure `owed(final, z) <= owed(old, z)` (at most `z` bytes asked for each unit spent) made a
  buffer and did not report it: avl's `bal_b`, `join_b` and `insert_b`, frags' `fill_b`, `fill_all_b` and `build_b`, the ring's
  `alloc_slots_b` and `new_page_b`. The bound they state is true, but their proofs did not show it: with no `ask`, it follows
  from the units alone. No released clause rested on them (mem-turn-peak is open).
- **Escape**: Verus counts what a fn reports and cannot see a buffer. The clauses were put in with a script over whole
  files, and each proved at once, which for this kind of clause says nothing.
- **Class**: C1 (a statement beyond its evidence); the gap was recorded, as row mem-ask-sites.
- **Catch**: `scripts/ask-sites.sh` (tools/ask_sites.py, in quick.sh and verify.sh): in each exec fn whose ensures speaks of the
  bytes, every step that may allocate, through fns without the Budget too, needs its report. A script over text, so it puts
  the step in front of review and proves nothing.
- **Class status**: open (row mem-ask-sites): an unproved script does not close it.
- **Evidence**: its first run named the eight; with the reports in, every one still proves. Demos "ask-sites" in gate-demos.sh.
