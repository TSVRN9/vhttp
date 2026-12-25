# The statement moved the connection to a path that it cannot use (MM-144, cl-stmt, 2026-12-25)

- **Defect**: `current_path` was the address of the newest non-probing packet, whatever the server had to send there with. A client that migrates and gave no spare connection ID leaves its server on the old path: RFC 9000 §9.5 says that an endpoint
  without IDs cannot follow. So does one whose new path failed to carry 1200 bytes (§14.2). The statement then read the round trip, the loss time and the probe timeout off a path the server does not use, and refused its acts
  (row mm-active-path).
- **Escape**: every run proved so far is at one address (`one_address`), where both readings are one. Nothing was proved of a client that moves, so no proof could fail.
- **Class**: C6. The statement had a MUST (§9.3) without the sentence that limits it (§9.5).
- **Fix**: `Act::Path { to }`, after the packet that would have moved the connection: it is on the path to `to`. `path_ok` asks for the ground: each ID left is set aside for another address of the client's that has none, or the path is known to
  be too small. `left_by` does not count a path that the connection stayed on as left.
- **Catch**: the act carries its ground, so a server that stays behind for no reason is refused. That our runs write the act is row mm-path-act.
- **Evidence**: `critic/lawful.rs`: `lemma_moves_without_id_rejects`, `lemma_moves_to_small_rejects` (the histories, accepted now), `lemma_stays_behind_rejects`, `lemma_path_unasked_rejects` (the breach, refused).
- **Narrowed at the landing**: the first form let the connection go to any address validated once, though its own path was in use, and took a challenge that found nobody on a path the client had left for proof that the path is too small. Now it goes
  elsewhere only if its own path is `unusable` too, and a path that carried 1200 bytes before (`carried_full`) is none too small. Refused: `lemma_goes_astray_rejects`, `lemma_left_is_small_rejects`.
