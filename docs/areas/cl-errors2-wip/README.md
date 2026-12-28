# WIP, not part of the tree (delete before the merge)

arm-e-quic.patch: the walk stops at the first packet in error and passes judge those behind (option R), quic only, ported to the
merged tree. `git apply` it on the merge commit of this branch. quic's tests pass with it and the modules touched verify on seed 0 one by
one; not run: quic whole, seeds. Left: quictls, shell.
