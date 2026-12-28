# A PATH_CHALLENGE declared lost is not asked again (cl-acts-paths, review by the coordinator, 2026-12-28)

- **Defect**: in the server, open (row mm-chal-lost). `Paths::challenge_waits` looks at the timer alone, so `Connection::ask_moved` asks nothing of a path left while the
  challenge sent there was declared lost and its time runs. RFC 9000 §9.3.3: "endpoints MUST validate the previously active path using a PATH_CHALLENGE frame"; §13.3:
  "A liveness or path validation check using PATH_CHALLENGE frames is sent periodically until a matching PATH_RESPONSE frame is received or until there is no remaining need for liveness or path validation checking."
  Nor is a lost challenge sent again on a path that no move leaves.
- **And in the statement**: the first `master::underway` (the same day) excused that run. Mended: it asks that the challenge's packet be not `missing`, and that no
  later challenge there was answered; the loss is asked of all the acts, so one declared lost after the leave is owed too (second review) (`critic::debt::lemma_lost_challenge_underway_rejects`, `lemma_answered_since_underway_rejects`).
- **Escape**: the excuse was written to what the server does (its timer), not to the RFC's sentences on a lost frame. `challenge_out`, next to it, had the clause.
- **Class**: a new excuse narrower than the clause beside it was not compared with that clause.
- **Sweep**: `challenge_out` and `owes_challenge` ask of loss already.
