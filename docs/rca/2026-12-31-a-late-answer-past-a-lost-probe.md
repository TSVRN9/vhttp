# A late answer to an older challenge brought back a path whose 1200-byte probe was lost (cl-recpaths14, row mm-late-answer; 2026-12-31)

- **Defect**: in the server. A path was challenged in a short datagram (the anti-amplification limit), that one was given up, a second
  challenge went in 1200 bytes and was given up too, and only then came the answer to the first. `Paths::answer_at` validated the path,
  left `mtu_failed` false (the path was not Validated when the probe expired, so `abandon_at` marked nothing) and put it back in the
  validation history. `master::path_failed` holds that path failed: a probe of 1200 bytes unanswered, nothing sent 1200 bytes there and
  no later challenge answered. `fall_back` could then take the connection to it, and data would go on a path never shown to carry 1200
  bytes (RFC 9000 §8.2.1, §14.2). Had the same answer come before the probe expired, the path would have been marked: only the order
  differed.
- **Run**: `a_late_answer_older_than_a_lost_probe_leaves_the_path_marked` (quic tests/path.rs); before the fix `mtu_failed(1)` was
  false and `last_validated` was 1.
- **Fix**: a path counts the kept challenges older than the last probe of 1200 bytes given up while its MTU was not confirmed
  (`SpecPath::lost`). An answer to one of those, on a path not validated, marks it (`path::shadowed`). An answer to a later one clears
  the count, as `master::path_failed` lets a later answered challenge clear the earlier.
- **Escape**: the expiry and the answer were each specified by what they do to the state at that moment, and no statement said that a
  path's verdict does not depend on which of the two came first. The statement over the acts did say it, and its proof over a run
  (row mm-rec-paths) had not reached the step.
- **Class**: a verdict kept as a flag set only if the other event came first. The other such flags of a path are `mtu_ok` (set by any
  answer, never taken back) and `mtu_failed` (now set on either order).
