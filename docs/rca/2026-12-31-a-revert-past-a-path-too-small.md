# The statement wanted a revert to a path that carries no 1200 bytes

- **Defect** (in the statement): `master::reverts_past` let the server go past the last validated address only where no connection
  ID was left to send there with, and `revertible` took an address found `too_small` for one to go back to. RFC 9000 §14.2 has
  the server send that path nothing but probes and closes. So a lawful run broke `acts_allowed`.
- **Run**: `shell/tests/respond_g.rs`, `a_revert_passes_over_a_path_that_carries_no_1200_bytes`.
- **Found**: reading quic's history of validated paths against `master::last_valid`, for the timer's road step (row
  mm-revert-too-small).
- **Fix**: `reverts_past` asks `unusable(x)` in place of `no_id_for(x)`, and `revertible` asks `!too_small(x)` too. Witnesses both
  ways in `critic/lawful.rs`.
- **Escape**: `path_ok`'s arm for a packet opened asked `unusable`; the arm for a revert, added later, named one of its two
  cases, and no critic history had a revert with a path too small.
- **Class**: one reason why an address cannot be used, asked by one arm and not by another. Closed: both arms of `path_ok` and the
  walk `last_homed` now go by `unusable` (`no_id_for` or `too_small`) and by nothing narrower.
