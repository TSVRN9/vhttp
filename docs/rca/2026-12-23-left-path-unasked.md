# The path the client left was not always challenged (mm-left-path, 2026-12-23)

- **Defect**: RFC 9000 §9.3.3: "In response to an apparent migration, endpoints MUST validate the previously active path using a
  PATH_CHALLENGE frame." `Connection::migrate_to` did so only when that path was already validated and fewer than three of the
  datagram's challenges were used. A client that moved twice before the first new path was validated, or whose datagram held packets that
  moved it several times, left a path that nobody asked: an on-path attacker's forwarding (§9.3.3's case) went unnoticed there.
- **What the spec let through**: `migrate_to`'s ensures said "if the path left is validated and a slice is free, its challenge is owed".
  The contract repeated the code's own guard, so the proof held and the gap read as a decision. `conn_step_on_datagram`, which
  callers see, said nothing of the path left.
- **Escape**: the quote stood above the code, and the citation gate checks that a quote is the RFC's, not that the clause below it has
  no condition the RFC lacks. It was found when the master statement wrote the duty without one (`owes_left`, MM-90).
- **Class**: C6, a MUST that no unconditional `ensures` states; the shape is new: a clause under a cited MUST whose premise is taken from the code.
- **Fix**: `ask_moved` runs once, at the end of each datagram, and compares the active path with the one before the datagram: the path
  the connection came to is challenged if it is not validated or being validated, the path it left always. A datagram's draw has four slices; packets that
  start a validation of their own may use two, so these two always have one.
- **Catch**: `conn_moved_asked` (crates/quic/src/api_spec/conn_paths.rs), a conjunct of `conn_step_on_datagram`: every datagram that
  moves an open connection leaves both paths asked, and its only premises are that the connection was and is open. `paths_out` in
  `conn_step_poll_transmit`: a poll that returns no datagram leaves no such challenge that may go. So the duty is stated once, at the
  interface, over the connection's two views, and no private fn's guard can narrow it.
- **What it costs a client**: the challenge to a path left while it was still being validated replaces the one in flight, whose answer then
  counts for nothing. A client that alternates between two addresses faster than a round trip validates neither until it stays; until then
  each is held to three times what it sent (§8.1). quinn keeps the earlier challenge when the path left was itself not validated, and
  so sends none for it; the RFC's MUST has no such exception.
- **Evidence**: `the_path_left_is_challenged_though_never_validated` (crates/quic/tests/stranded.rs).
- **Left**: that no life of the shell sleeps on `owes_left` (carryover `mm-left-path`).
