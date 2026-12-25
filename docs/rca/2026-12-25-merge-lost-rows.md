# 161 open and closed rows, and six clauses, lost in a merge (2026-12-25, cl-m3)

- **Defect**: the merge 886ac7f30 on phase-cl-m3 kept 195 of 356 rows of docs/carryovers.tsv. A script that keeps both sides of a conflict
  looked for `=======` anywhere in a line, not at its start, and cut what lay between two false hits. In the merge of phase-cl-m2 six
  `ensures` of streams/emap and streams/pend went too: both sides had moved the same clause, and removing the duplicate removed both.
- **Escape**: it was pushed without scripts/carryovers.sh, which finds a lost row. That gate would have stopped earlier, too: it takes a merge whose
  subject lacks `into phase-X` for a merge into main and ends there, before it compares the rows.
- **Class**: C1 (a statement beyond its evidence): a merge taken for right because it builds. A lost row breaks no build, and a lost
  `ensures` only where a caller needs it.
- **Catch**: rows and clauses were restored on the same day (11c63d036), before any merge into phase-srv-int. The rows were then compared
  by ID with phase-srv-int, cl-m1, m2, m45, m6 and m7: none is missing. Skill branch-handover, step 1, has the subject to write, the comparison and the
  count of clauses.
- **Left**: no gate counts the clauses that a merge drops; the step in the skill is by hand.
