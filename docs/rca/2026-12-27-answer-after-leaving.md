# An answer that the server need not take was held against it (MM-210, cl-paths, 2026-12-27)

- **Defect**: `master::path_back` and `left_stranded` took every answer to a challenge for a validation that the server must have made (`proves_at`). A client that moves from `x` to `y` while the challenge to `x` is out has the server
  ask `x` anew (`quic::conn::cids::ask_moved`, RFC 9000 §9.3.3); the answer to the first challenge then validates nothing. A server that went back past `x` later was refused. So was one that found an address too small where the client had
  answered from it in a small datagram.
- **Escape**: `path_back` was written with critics, but no proof that a run meets it (mm-path-act). The first try at the proof met it.
- **Class**: C12: a clause that refuses a lawful server. "A path validation might be abandoned for other reasons besides failure. Primarily, this happens if a connection migration to a new path is initiated while a path validation on the
  old path is in progress." (§8.2.4). One spec fn stood both for what a server may take from the acts and for what it has to.
- **Fix**: two readings. What it may: `proven`, `small_sure` (it has to know better), `usable_at`. What it must: `proven_sure`, `too_small`, `usable_sure`: a Handshake packet, or the answer to a challenge still waited for, whose data went to no other
  address, while the connection did not leave the address (`sure_answer`, `sure_out`). The connection may leave where `!usable_sure`, must where `!usable_at`, goes to an address with `usable_at`, and passes over none with `usable_sure`
  that was validated later (`may_leave`, `left_stranded`, `back_to`).
- **Catch**: `critic::lawful::lemma_left_unanswered_rejects` (what was refused); the breaches `lemma_back_too_far_rejects`, `lemma_stays_unanswered_rejects`; and the proof: `went_back_run::lemma_whole_back` has `path_back` of every life of a
  run, and that none stays stranded, so a clause that refuses what the server does no longer verifies.
- **Evidence**: by the proof, not by a run that was refused.
