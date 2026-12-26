# A conflict marker in an old commit counted as a carryover row (C21)

**Defect.** `scripts/carryovers.sh` was red on phase-cl-received and on every branch that merged it: "`<<<<<<< HEAD` was removed (a floor line once present stays)".
Merge 2da309df3 had left that marker in docs/carryovers.tsv; d0f1aa49e took it out. `tools/ratchet_walk.py` in its `ids` mode reads each commit of a branch and took
the marker for the id of a row, which may never go.

**Escape.** The merges were pushed without `scripts/textgate.sh`, which refuses a marker in the tree. The walk came later and blamed the commit that mended the file, for good: a pushed
commit cannot be taken back.

**Class.** C21 (merge residue), and a gate that no later commit can turn green.

**Fix, catch.** The walk leaves git's marker lines out of the ids. They hide nothing: a row inside the conflict is still one that has to stay, and a marker in the tree still fails textgate.sh.

**Evidence.** gate-demos.sh: "a conflict marker taken out again" passes, "a row lost with the markers" fails.
