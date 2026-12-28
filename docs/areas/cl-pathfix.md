# cl-pathfix: paths after an audit and a sweep (stopped at the usage limit, 2026-12-28)

Not ready to merge: nothing here has passed the hand-over checks. No `Ready:` line.

## Done (committed on the branch)
- Finding 3, row cl-pathfix-reset-end: a stateless reset keeps a closing connection's end (RFC 9000 §10.2.2).
  docs/rca/2026-12-28-reset-moved-the-end.md; row cl-pathfix-end-upper open.
- F4, row cl-pathfix-left-fallback: the server reverts to the path the client was last heard on.
  docs/rca/2026-12-28-reverts-to-the-path-left.md.
- The six cases of the sweep: a row each and crates/quic/tests/sweep_paths.rs (failing tests ignored, naming their row).
- On finding 3 and F4 as first committed: `cargo test -p quic` and the cheap gates (textgate .. stub-gate, cite, connview, sc_rel)
  passed. Not run since F4's last commit.
- Verus: the agents ran slices while working; the parent has no whole-crate verdict. Its one `quick.sh quic` was killed for memory
  (no verdict). The seed runs of the agents for findings 3 and F4 were stopped unfinished.

## Not done: patches in wip/cl-pathfix (both apply to 769fe6a87)
- f1-commits.patch (`git am`): finding 1 (a split keeps the validated path's ID), F3 (retirement) and F5.
  Proved on seed 0: quic's modules for the split and for no_fallback. Left: path_followed's users in quictls (followed,
  qsg::apply) and shell (roads, critic::roads), seeds 1-4, check of rows cl-pathfix-retired / split-inactive /
  two-validated and the RCA in the patch.
- f1c-second-move.patch (`git am`), then f1c-uncommitted.patch (`git apply`): retire the ID of a path the connection left
  (row cl-pathfix-second-move). The bug is NOT fixed: nothing calls leave_cid yet. The list of what is left is in the
  message of the patch's first commit.
- F1 (row cl-pathfix-spare): not started; it uses the second move's mechanism.
- F2 (row cl-pathfix-old-used): not started.

## Next step
1. Check what is committed: `scripts/quick.sh quic`, then `shell`, alone on the machine (one whole-crate
   run takes 6 GB and more; beside other Verus runs it is killed). Then the changed modules on seeds 0-4.
2. `git am` the f1 patch, finish its list, close its rows.
3. Then the second move, F1, F2.
4. The rows are owned by phase 12 because docs/roadmap.md has no cl-pathfix yet; the merge may move them.
   Remove wip/ before the hand-over.
