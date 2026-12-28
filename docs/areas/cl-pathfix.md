# cl-pathfix: paths after an audit and a sweep (2026-12-28)

Handed over after quick.sh (seed 0) on changed modules and the cheap gates. No whole-crate Verus run and no seeds 1 to 4: the merge has them.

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

## Findings 1, F3, F5 (merged from pathfix-split)
Rows cl-pathfix, cl-pathfix-retired and cl-pathfix-split-inactive closed; docs/rca/2026-12-28-validated-path-robbed.md. An earlier attempt with ghost fields (`SpecPath::ahead`, `lost`) was dropped for
`home_ids`, which reads the history that `Paths` has already; its tests are crates/quic/tests/path_split.rs.

## Not done
- The second move (row cl-pathfix-second-move): two unfinished patches, `wip/cl-pathfix/f1c-second-move.patch` and `f1c-uncommitted.patch`, are only in the history, in commit e4dd5959e. Nothing in them calls `leave_cid` yet.
- F1 (row cl-pathfix-spare), which uses the second move's mechanism, and F2 (row cl-pathfix-old-used): not started.
- What the statements still accept: rows cl-pathfix-later, cl-pathfix-new-id, cl-pathfix-two-validated, cl-pathfix-order-kept, cl-pathfix-end-upper; and cl-pathfix-closing.
