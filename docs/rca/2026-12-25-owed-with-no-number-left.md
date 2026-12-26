# A probe was owed with no packet number left, and one timeout was not judged (MM-169, MM-170, cl-owes3, 2026-12-25)

Found by cl-owes3, lifting `Duty::Probe` of 1-RTT to the lives.

- **Defect**, by clause:
  1. `able` (MM-169) let a duty that sends a packet be owed by a connection that has used up its packet numbers, or whose key sealed all it may. RFC 9000 §12.3: it MUST close without sending a CONNECTION_CLOSE or any further
     packet. `debt` of `Duty::Close` said so; the probes and the frames did not, so the statement refused a server that keeps the rule.
  2. `pto_due` (MM-170) judged nothing past a clock of 2^62 microseconds. The arithmetic of the deadline may be off there (row mm-loss-sat), but a 1-RTT probe timeout before the handshake is complete is wrong at any time (RFC 9002 §6.2.1), and
     it passed.
- **Escape**: `asleep_ok` was an open clause for probes, so no proof of ours met the first. The second was an escape wider than its reason.
- **Class**: C6 for the first, a clause stricter than the RFC; for the second, a clause laxer than the RFC.
- **Fix**: `able` asks `!spent(..)` of every duty that sends (`puts_out`). `pto_due` past 2^62 still asks for the completed handshake.
- **Catch**: `critic/held.rs` (`lemma_spent_owed_rejects`, and `lemma_spent_settles_rejects`: a spent connection must still use what it received), `critic/decided.rs` (`lemma_pto_unfinished_rejects`), `critic/rests.rs`
  (`lemma_waited_unprobed_rejects`).
- **Same day, a proof that did not pass was pushed**: `critic/silent.rs` failed at two calls from commit 10f6e7834 on, since `observe_ok` had come to ask for `slots_sound` and only the edited modules were checked. The full `quick.sh shell` found it. Both calls are
  proved now.
