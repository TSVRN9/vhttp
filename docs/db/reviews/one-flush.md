# Review: one flush a commit, and pages shared

A fresh reader attacked `db_disk::ring` as a database uses it, on d159071f, with a drive that keeps the premises and with one that loses writes. **On a drive that keeps the premises: no commit lost, no wrong answer.**

## Found, and what became of it

| | finding | answer |
|---|---|---|
| 1 | the README, `cli.md`, `engine.md` said that a lost write costs "the last commits"; a lost choice of slot took 1021 of 3061, all since the last checkpoint, and `open_checked` accepts the file | said everywhere a user chooses, `dbsh --help` and `create_as` too |
| 2 | "one old or lost block is noticed" was said of all files | said of those with two flushes; a line of its own under "What is not guaranteed" |
| 3 | a lost write of a slot was said to lose commits in silence; it makes the file refused as `Log` (37 of 37), and no test lost one | corrected; `db/disk/tests/ring.rs` and `db/kvdb/tests/flushes.rs` lose those too |
| 4 | a program from before the option calls such a file damaged; the format's name did not change though the text said it does with any change of the log | said. The name stays: a new one would refuse all sound files of the default kind |
| 5 | `head` did not look at byte 17, so `--grow-mib` made a file longer and then refused it | fixed, test in `shell.rs`; `head` returns the kind too |
| 6 | sizes given for two flushes only: 251 pages a MiB of log, 216 with one | both given |
| 7 | that a file opens as the kind it was made was tested but in no contract | proved: `dbkv::kind::theorem_kind`, after any crash and opening |
| 8 | `--one-flush` on a file with two is ignored | `dbsh` says so |
| 9 | a refused file may have had its log written anew | said; the contents are the same, as its test shows |
| 10 | "about twice as fast" holds for slow flushes only | corrected |
| 11 | a stale comment in `cache.rs` | corrected |

## Attacked and found sound

- Power cut at each of the first 140 calls after `create`, then at every call of the next open: 14,652 opens. Leaving out `clear` in `Ring::open` makes this fail at once.
- 150 seeds a kind with torn and unstable reads, cuts during recovery, files made longer; 6000 shuffled or spoilt logs of each kind; every value of byte 17, sealed or not.
- Four sessions that mix `run`, `run_lazy` and `sync`, 25 seeds of 25 cuts a kind: nothing told was lost.
- Sharing pages instead of copying them, by reading: nothing changes a shared page in place.
