# A challenge's wait that a later round trip moved (cl-quits, 2026-12-28)

- **Defect**: the connection gave a challenge up three PTOs after it was sent, the PTO being the largest of all its paths' when a timer
  looked (`path::expired` with `v_pto_spec`). `master::waits_until` fixes the wait at the send. A client that moves to an address that does
  not answer, with an acknowledgement of what went to the old one making its round trip longer: between the two times the statement has the
  address given up and the current one the last validated again, and the server still sends to the new one. A third path with a long round
  trip lengthened the wait too.
- **Escape**: RFC 9000 §8.2.4 names "the current PTO" without saying of which moment, and the server's timer code took the one it had at
  hand. No statement read the path's expiry against the history until `master`'s clause of a run did.
- **Class**: a deadline recomputed from state that moves, where the rule it serves is told of the moment the thing was started.
- **Catch**: the path table holds the wait (`Path::wait`), set as the PATH_CHALLENGE goes out: the larger of the path's and the active
  path's PTO (`Connection::chal_pto`). `path::expiry` takes no PTO, so no caller can hand it a later one.
