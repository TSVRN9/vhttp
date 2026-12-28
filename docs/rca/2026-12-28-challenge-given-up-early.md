# A challenge given up before its three PTOs, after a shorter round trip was sampled

- **What**: a sent PATH_CHALLENGE was abandoned at `sent + 3 × pto()`, with `pto()` read when the timer ran (`Paths::on_timeout`,
  `deadline`, `challenge_waits`). A round-trip sample taken after the challenge left (an ACK without a PATH_RESPONSE) shrinks
  `pto()`, so the server gave the path up, and fell back from it, earlier than `master::waits_until` allows: that counts three PTOs
  as the challenge was sent. The server then sent to the fallback address while the statement's `current_path` still named the path.
- **Found**: by reading, settling what row mm-past-full may forget (the path dropped must not be the current one).
- **Why not caught**: `expiry` was stated over the caller's `pto_us`, so the proofs hold for any value of it; no lemma yet compares
  the server's timer with `waits_until` (a client that moves: row mm-rec-paths).
- **Class**: C9 (two layers with two notions of one time: the timer's, read at expiry; the statement's, fixed at the send). The
  time is now part of what `take_challenge` records (`Path::wait`), and `expiry` cannot be stated without it.
- **Fix**: a sent challenge is timed by the longer of the probe timeout as it left and the current one (`wait_of`). `PATH_BYTES`
  232 to 240; `conn_mem_cap` up 128, taken from `H3S_PENDING_BYTES`.
- **What is left**: the current `pto()` is the longest of all the table's paths, so the server may wait longer than
  `waits_until` (which takes the current path's and the challenged one's). Not changed here.
- **Catch**: tests/path.rs `a_later_shorter_pto_does_not_cut_a_challenge_short`.
