# ct-check's asm step judged whatever executables its target directory held

Defect: the asm step ran `ct-front asm=` on every file `find` listed in `$CT_TARGET_DIR/shipped/release` with the
executable bit. In the coordinator's integration worktree that directory still held a `server` binary from an old
layout (04:19), so the same tree gave a different asm verdict there than in the A10a worktree, where only `os` exists.
A stale binary could add rejects, or (with a pending entry naming its roots) hide that the shipped one changed; either
way the verdict was not a function of the tree.

Fix: right after the shipped dump build, ct-check runs the same cargo build again with `--message-format=json` (every
unit is fresh, so no compiler runs and no dump is rewritten) and keeps the `executable` of each `compiler-artifact`
message in `$CT_OUT/shipped/executables.txt`. The step fails if the list is empty or names a missing file, and the asm
loop reads exactly that list.

How it escaped: C1 wrote the loop against a clean target dir (one executable) and checked it there; nothing compared the
directory with what the build produced.

Class: a gate whose verdict depends on directory state the run does not own (leftovers of earlier builds or layouts).
Catch: a gate step takes its inputs from the producing tool's own record of this run (cargo artifact messages, a
dump the run wrote after an `rm -rf` of its out dir) or a pinned list, and fails on a missing one; never a directory
listing. Other steps checked (CT-ASM C4b): every dump read is `$CT_OUT/<run>/mir-<crate>.json` for a fixed crate list
after `rm -rf $CT_OUT/<run>` (`dump`); the asm `report-*.txt` and E9's `vrun/*.txt` globs read directories the run
empties first; ct-binary.sh's `rlib_of` globs `deps/lib<crate>-*.rlib` but fails unless exactly one exists and the
source stamp wipes the dir on any input change (and ct-binary is retired by CT-ASM C3).
