# Six size axioms in the byte meter, shown by no fast check (2026-12-22, cl-membound2)

- **Defect**: b73de8782 and eb40f02d9 (this branch, never offered) gave Verus the sizes of six types with `global size_of T == n`: two in
  byteq, four in quic. Each is an axiom to Verus (`--no-cheating` refuses it as an `assume_specification`), so the trusted base had grown.
  rustc checks the same line, so no size was wrong. A commit message and docs/areas/cl-membound2.md called this "checked by rustc" and left out the axiom.
- **Escape**: both commits were checked with `scripts/dev.sh` only. It runs without `--no-cheating`, since it assumes the fns outside its
  targets, and its own search for holes read the text of fns, not the items beside them. The strict run came first at h3, hours later.
  The project had met this before: e90f994e2 and b9c60839a took the same line out of crypto and h3.
- **Class**: C1 (a statement beyond its evidence).
- **Fix**: no size is given to Verus. `ask_z()` is the largest of the sizes the fns name, whatever they are, and at least 256 (quic) or
  1024 (h3), so the proofs need no number; that each size is within that is a rustc `const` assertion beside it, outside the proofs, as
  the ring's `PAGE_BOX_BYTES` has. `arena_z()` is the same for byteq's arena.
- **Catch**: `scripts/dev.sh` says NOT PROVED while a crate it checks holds a `global size_of` or `global layout` (tools/dev.py,
  `GLOBAL`); quick.sh and the merge already refuse it with `--no-cheating`.
- **Evidence**: `quick.sh byteq`, `quic` and `h3` exit 0 with the axioms gone; dev.sh on a tree with one says NOT PROVED.
