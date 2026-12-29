# A path validation's deadline moved with the round trips (cl-pathact, row mm-path-backoff; 2026-12-28)

- **Defect**: in the server. A path kept when its PATH_CHALLENGE went out, and `Paths::on_timeout` and `deadline` added three times the
  connection's PTO **as it was when the timer looked**, the largest of all its paths. A client moves to an address that does not answer and
  acknowledges late, so that a round trip estimate grows: the validation ends later than it did when the challenge went, and the server goes
  on sending to the new address past the time at which `master::current_path` has it back on the last validated one. RFC 9000 §8.2.4 recommends
  three times "the larger of the current PTO or the PTO for the new path", a timer set as the validation begins.
- **Fix**: `take_challenge` stores the deadline, three times `Connection::chal_pto` then (the larger of the active path's and the challenged
  one's, by the round trips held: what `master::waits_until` says). `path::expiry` reads it; a send's timers leave it later than the send.
  `theorem_expired_rfc9000_8_2_4` speaks of three PTOs **as they were at the send** (the event `Asked` records that PTO), not of the PTO at
  the expiry.
- **Escape**: the theorem and `expired` were both stated with a PTO handed in at the time of the timer, so they agreed with each other; only
  `master` said which PTO, and no proof joins the two (row mm-path-backoff).
- **Class**: C9 (two layers with two notions of one fact: the deadline).
- **Evidence**: tests/path_given_up.rs `a_challenge_keeps_the_deadline_it_went_with`, which fails without the fix.
