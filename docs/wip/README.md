# WIP of cl-dqrows, unverified (snapshot 2026-12-28 05:21 UTC)

Not part of the build. The code on the branch is as verified; these patches are agents' work in progress.

- `cl-dqrows-evict.patch` (row dq-evict-as-lost): apply with `git apply --3way` on cde53b661. Its first part is a commit of
  the quic half (a record given up for room is no congestion signal); the rest, shell's model, was being proved.

Left: verify quic and shell, then close the row.
