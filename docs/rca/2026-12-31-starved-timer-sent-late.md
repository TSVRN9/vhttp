# A timer put off for want of connection IDs, and a send on a failed path

- **Defect**: a turn and `Server::part` serve a connection's due timer before they act for it
  (`2026-12-29-validation-expired-served-late.md`), but the timer unit ran only on a draw holding four new connection IDs.
  On another draw `Server::part` sent the connection its GOAWAY, or an ACK, without the timer served: after a validation's
  deadline, to the path that failed (RFC 9000 §9.3.2, §8.2.4). A turn's work could be put off the same way, and
  `serve_again` could leave a timer unserved before the transmit.
- **Run** (`crates/shell/tests/respond_g.rs`, `a_validation_over_is_acted_on_before_a_part_on_a_draw_without_ids`): it
  failed before the fix with an ACK to the abandoned address.
- **Cause**: one call did two things with different needs. `on_timeout` abandons validations, detects loss and probes,
  none of which needs a new ID, and it issues owed connection IDs, which does (§5.1.1, a SHOULD). The shell gated all of
  it on the draw.
- **Class**: C9: a duty that cannot wait was made to wait by another duty that can. The class is any unit with a
  precondition on the draw that also serves a deadline.
- **Fix**: `Connection::on_timeout` takes `ids`; without it no ID is issued (`issued_g` unchanged, proved at every layer)
  and the IDs stay owed until a later draw. The shell's timer unit runs on any draw, passing `part_fresh`
  (`units_g/impl_units.rs`). `Units::spare` is gone, and no turn or part step puts a timer off.
- **Catch**: the run above, and `a_backlog_step_without_ids_is_taken`. `Units::on_timer_of` has no precondition on the
  draw, and `on_timer` ensures `timer_ran` with no `starved` disjunct.
- **Statement**: unchanged. The theorem's draw rules hold as they are: the unit's randomness is still the drawn pool's.
- **Escape**: the earlier RCA listed the starved `Server::part` under "Left open" and row `mm-path-late-expiry` carried it
  as a bound on the adversary's draws (two bad draws), not as a send on a failed path. No test drove a starved part.
