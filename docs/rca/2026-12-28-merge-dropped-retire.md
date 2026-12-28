# A merge dropped `d is Retire` from `lifted`: the statement owed no RETIRE_CONNECTION_ID (cl-acts2, 2026-12-28)

- **Defect**: the merge of phase-cl-close-acts into phase-cl-acts2 left `master::rests::lifted` without `Duty::Retire`, which every parent had: phase-srv-int on a line
  of its own, the other side inside `d is Settle || d is Retire || d is Stop`. git resolved the two edits without a conflict by taking neither. A server that never
  retired the IDs its client asked it to (RFC 9000 §5.1.2) might then rest. It was in no pushed head that claimed to pass.
- **Escape**: none past the checks: the whole run of `shell` failed. The type check and the cheap gates were green.
- **Class**: C12, the other way round: a clause weaker than the RFC, by a merge.
- **Catch**: `critic::rests::lemma_waited_unretired_rejects`, the critic of that duty, which was there before and failed. All spec fns of the merged tree were then
  compared with those of each of the four branches, clause by clause; nothing else had been lost by accident.
- **Evidence**: on a0c742750's parent ba2ce9070, `lemma_waited_unretired_rejects`: `lifted(.., d)` not satisfied; with `d is Retire` back it passes.
