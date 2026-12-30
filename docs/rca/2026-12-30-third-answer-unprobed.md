# The third answer of a datagram left the active path with no second validation (C6)

**Defect.** RFC 9000 §8.2.1: "the endpoint MUST perform a second path validation by sending a PATH_CHALLENGE frame in a datagram of at least 1200
bytes". quic starts it as an answer is taken (`on_path_response`, two of a datagram's four challenge draws) or with "the next packet on the path".
A datagram that answered three challenges spent both draws on the first two, and if the third path was the active one, no later step of that
datagram asked it. A client that then sent nothing more was never probed, and the server kept sending on a path validated only with a short datagram.

**Escape.** `conn_probes_kept` allows a path to be left unprobed once both draws are spent. No statement said what an open connection owes on its
active path at the end of a datagram; `master::owes_wide` asks for it over a run, and no proof had reached it (row owes_wide, docs/areas).
The 2026-12-28 fix covered a path moved to (`ask_moved`), not one the connection stayed on.

**Class.** C6 (a promise in a comment that no `ensures` keeps): "owed later" with no statement of when.

**Fix.** At the datagram's end an open connection that moved, or that took a 1-RTT packet and whose active path still waits for its second
validation (`Paths::needs_mtu_probe` and not failed), runs `ask_moved`, which asks the active path. The slice is there: an answer implies a 1-RTT packet,
so no further pass of the datagram follows that would need the slices (`lemma_probed_long`: a datagram of no 1-RTT packet leaves no path newly
waiting, since PATH_RESPONSE is a 1-RTT frame, RFC 9000 §12.4).

**Catch.** `quic/tests/path_given_up.rs`, `the_third_answer_on_the_active_path_gets_its_second_probe` (fails without the fix). For the class, a
proof: `conn_inv` now says an open connection's active path waits for no second validation (`conn_paths::act_probed`), so every op of
`ConnApi` must leave it so.

**Statement.** `master::owes_wide` in `Duty::Challenge` (docs/rca/2026-12-27-second-validation-unstated.md).
