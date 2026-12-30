# A timer's path act could name the address the acts were already at (fixed)

**Gap.** `woven::strayed` (cl-recpaths5) adds `Act::Path { to }` at the end of a life's acts when a failed validation takes the server
past the last validated path. Where the last of those acts is a packet followed from `to` itself, the act moves nothing, and
`path_ok` refuses it (`to != current_path`). `roads::off_road` (cl-recpaths8), which had every `Act::Path` right after an opened
packet of another address, does not hold of such an act, and `roads::lemma_off_open` did not verify on the join.

**Run.** None: found at the join by whole-crate verification. No test and no proof that such a run exists.

**How it was missed.** The two branches were verified apart: `off_road` was written where no act but `pathed`'s existed, `strayed`
where `off_road` did not.

**Fix.** `strayed` leaves such an act out; `off_road` speaks of the `Act::Path` acts that stand behind a followed packet, which is
all `act_ok::lemma_path_arm` reads. No clause of the statement and no premise changed.

**Class.** C11 (a merge of two parts each proved alone).
