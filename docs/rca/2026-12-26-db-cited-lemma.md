# A lemma that three documents called proved, and that nobody had written

**Found** by phase-cl-db-finish, 2026-12-26, while closing U8 of docs/db/reviews/second.md.

**What.** `db/disk/src/log.rs`, `db/pager/src/place.rs` and docs/db/reviews/answers.md said that a block left from an earlier use of the log is refused,
and named `log::lemma_other_gen` as the proof. No branch has ever had a lemma of that name (`git log --all -S`). The code did refuse such a block; that was only tested.
Two other names in comments pointed nowhere as well (`sem::cmp_op`, `sem::disown`), left from renames.

**Why it was not seen.** A comment and a document are not compiled. Verus fails when a proof calls a lemma that is not there, but nothing called this one: it was to be a statement for
readers, at the end of a chain, and the review's answer was written from the comment and not from a run.

**Fix.** The lemma is there and proved: with a block of another generation in the log nothing is found, or only what ends before it at a flag that was already torn. The answer to U8 also left open
"an old block that is in the wrong place too". That is now answered: it cannot be proved, since it is false. Place and generation are 8 bytes side by side under a CRC of 32 bits, which is certain for 4.

**The class: a document vouches for an item that does not exist.** `db/names.py`, run by `db/verify.sh` before all else, looks up each `path::name`, `lemma_*` and `theorem_*` that docs/db and the comments of db/ name in
backticks. On the tree before the fix it reports all of the places above. What it cannot see: that the item says what the sentence says of it.
