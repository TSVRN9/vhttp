WIP of cl-pathfix, snapshot of uncommitted agent work. Patches apply to 769fe6a87; none is verified unless said.
- f1-commits.patch (git am), then f1-split.patch (uncommitted): finding 1 (split keeps the validated path's ID), F3 (retirement) and F5. Left: finish proofs, tighten
  no_fallback/path_followed, RCA of finding 1, close rows, verify.
- f1c-second-move.patch (git am), then f1c-uncommitted.patch: retire the ID of a left path (row cl-pathfix-second-move). Left: all verification, RCA, test, row.
Committed on the branch but NOT yet checked by the parent: finding 3 (reset end) and F4 (revert to the path last heard on):
quick.sh on changed modules and the cheap gates are still to run.
Still unstarted: F1 (row cl-pathfix-spare, after f1c), F2 (row cl-pathfix-old-used).
