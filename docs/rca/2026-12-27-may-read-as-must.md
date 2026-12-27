# A server that shares no connection ID was held to have one left (MM-210, cl-paths, 2026-12-27)

- **Defect**: `master::no_id_for` excuses a connection that stays behind when its client moves and no connection ID of the client's is left for the new address. It counted as left every ID that `cid_for` lets go there, also one in
  use at another address that the client reached with one ID of ours. RFC 9000 §9.5 says of such an ID that the endpoint "MAY continue to use the current connection ID with the new remote address". A server that makes no use of the MAY had an ID by the clause and none in fact, so its
  `Act::Path` was refused. Ours is one: `assign_dcid` shares the active path's ID alone.
- **Escape**: the clause for "no ID left" was written as the negation of the clause for "this ID may go". A permission and its negation do not split the lawful servers: what a server may use and what it must have are two sets.
- **Class**: C12: a clause that refuses a lawful server.
- **Fix**: `own_id`, the IDs that a server has for an address whatever it made of the MAY: given under one number that names no other ID, not retired, and gone to no other address. `no_id_for` counts those. `shares_id`: an address that shared an ID may have had to give it up.
  For the class: skill theorem-clauses, "From cl-paths".
- **Catch**: proved of every life whose client moves: `stayed_run::lemma_whole_stayed`, so the clause and the server can no longer drift apart.
- **Evidence**: accepted: `critic::lawful::lemma_moves_without_id_rejects`; still refused, a server that has an ID for the new address and stays: `critic::lawful::lemma_stays_behind_rejects`.
