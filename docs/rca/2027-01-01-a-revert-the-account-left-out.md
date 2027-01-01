# The account wrote no `Act::Path` where its own test of need was not the statement's

- **Defect** (proof account, not the server or the statement): `woven::strayed` wrote the act after a timer only if the new
  path was not the one validated last. The statement reverts to the newest validated address that is not `path_failed`; the
  server drops a path that was found to carry no 1200 bytes. Where a later packet came from that address, `path_failed` does
  not hold of it, so the statement stays and the server goes back. With no act, `current_path` was the dropped address: the road step
  (`road_upto::road_view`) was false there, and every later datagram failed `sent_allowed`, so `acts_allowed`'s premise was
  false of a lawful run.
- **Run** (read, not executed against the account, which is ghost): `crates/shell/tests/respond_g.rs`,
  `a_revert_passes_over_a_path_that_carries_no_1200_bytes`, the server's side of it.
- **Cause**: the account decided whether the statement needs telling by a field of the server's paths, which stands for the
  statement's answer only while the two drop the same paths.
- **Class**: an account that writes an act on a condition of the code's state, where the statement reads a fold of its own.
- **Fix**: `strayed` also writes the act where the acts do not have the server where it is (`woven::off_stated`), in the
  statement's own `current_path` and `path_failed`. `master.rs` and the server are unchanged.
- **Catch**: `road_joined::lemma_road_changed` proves the road step of every timer, with no premise; it fails with the
  condition narrowed again.
- **Escape**: the timer's road step was a premise (`road_left`), so nothing tried the condition against the statement.
