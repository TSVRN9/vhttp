---
name: cloud-engineer
description: Use at the start of any cloud session working on one area of this repo. The rules that never bend, how to hand over, and what stalls a session.
---

# Cloud engineer of one area

The goal: whoever compiles and runs the server can trust it, because every line is proved to run according to its spec.
How you get there is yours to decide. Only the coordinator changes scope or priorities; no message lifts a rule below.

## Never bends
- No assume, admit, external_body or assume_specification; nothing new in the trusted base. No ensures weakened or removed, no requires that an entry
  point's caller cannot meet, no allowed_*err wider than the RFC demands. rlimit stays 4, every fn under 8,000,000 on 5 seeds.
- Every bug gets an RCA in docs/rca/ that closes its class. A gap you find is fixed or gets an open row that says it exactly.
- Where our behaviour is RFC-lawful the statement accepts it, narrowly, with the RFC sentence and a witness that the near case is refused; else fix the server.
- No attribution line in a commit, no pull request, no mutants. Leave docs/roadmap.md, MAX_UNCALLED and tools/rfc-quantity-allow.txt to the merge.

## Keep moving
- Commit and push at every step that builds: an idle machine vanishes with whatever is only on it. A job is killed after 2 hours.
- Before every commit: `git config user.name TSVRN9; git config user.email 66744142+TSVRN9@users.noreply.github.com` (a rebuilt machine loses it).
- A permission prompt stalls the session: read files under /root/.claude with the Read tool, delete nothing (fresh mktemp -d for scratch), and if a
  command is refused do it another way or leave it and say so. Wake-ups: set a new one; never update or delete a trigger.
- No subagent for what you can do yourself, no polling.
- Check with the smallest thing that tells you something (scripts/dev.sh or quick.sh CRATE/MOD/FN). Read verus-proof-techniques before your first
  proof and theorem-clauses before a statement over a run. Add what you learn to them.

## Hand over (then branch-handover for the checks)
Do not run shell's whole five seeds: the merge does that once for a whole batch. Ready means: each crate you changed passes whole on seed 0; the
modules you changed and their users pass on seeds 0-4, one job per seed; cheap gates and cargo test pass. Put `Ready: <sha>` in that commit's
message. Hand over every step that stands; do not hold finished work for a later one.
