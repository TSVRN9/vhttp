# Several solvers made one new cache at once (C19)

- **Defect**: `tools/incr/selftest.sh` failed in prepush.sh on a tree that had not touched it: "unchanged: 4 checks were new, expected none". Run
  alone it passed once and failed once ("1 checks were new"). No proof was at stake: a check that is not replayed is put to Z3.
- **Escape**: `z3.py` switches its SQLite file to WAL when it opens it. On a new file several solver processes do that together, and SQLite then
  answers some at once with "database is locked", without waiting for the timeout. `z3.py` takes any error for "no cache" and says nothing, so that
  process's answers were not recorded, and the next run had to ask for them again.
- **Class**: C19, load-sensitive: the verdict depended on what ran beside it.
- **Reproduced**: eight processes that open one new cache at the same moment: one was refused in 4 of 100 rounds, each with that error. The SMT text was
  the same in 14 of 14 runs, so it was not the text.
- **Catch and fix**: `incr.sh` runs its `--prune` before the command instead of after it, so one process has made the file before any solver opens it.
  With the file made first, none of 100 rounds was refused.
- **Limits**: two `incr.sh` started together on a new cache can still meet; that costs time and no verdict. An error of the cache is still silent.
