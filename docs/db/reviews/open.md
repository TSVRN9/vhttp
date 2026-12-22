# Review of phase-db-open: open any file

At `af4f1937`, and again at `fd6b43cb` (on one device now, with values up to 2^30 bytes): `btree/src/{check,big,chain}.rs`, `pager/src/{check,vol,kv,pager}.rs`, `kvdb::db::{open, open_known}`. Worst first; the owner is `phase-db-open` unless said.

**Verdict.** The statement is the one that was missing: on devices that do not fail, `open` returns `Err` only if some outcome of the
crash is no database, or a size is out of range. So a healthy database opens: the first half of K1 is answered, and an `open` that always
fails no longer verifies. The check is exact in both directions (`check::tree`: what it accepts `holds`, and it accepts whatever does). `any.rs`
tests it well.

**Long values** (`big.rs`, `chain.rs`): well stated. `holds` gives each page one owner, chains included, so nothing leaks; `get`, `first`, `put` and `delete` have
bounds that count the value's pages. Each check walks a chain by its length, so a made-up file cannot make it run in circles.

The session has ended: every open finding here now belongs to `phase-db-lead`.

## Findings

### O10. Medium: what `Ok` and `Err` say on a real drive

The result is tied to the bytes only under `!dev@.faulty || !recovers_to(m).contains(None)`. Who can meet it, who can check it:

| device | bytes | `Ok` says | who knows to be here |
|---|---|---|---|
| never fails | any | the map is one a crash there could give | nobody: `faulty` is ghost, and every drive may return an error (premise 4) |
| any | every crash outcome is a database | the same, and no crash meanwhile makes it worse | a verified caller, from `theorem`; for others, "this program wrote it and the disk kept its premises" |
| may fail | some outcome is none | `d.inv()`, not dead, a new history | the rest: a foreign file, **and our own file with a bad block** |

So on real drives the last row is what holds for "any file", and there `Ok` does not say that the map has anything to do with the device's bytes before. `Err` is
no better: `dev@.faulty` alone excuses it, so on a real drive a refused healthy database breaks no statement (K1).

What still holds in the last row is worth saying in `interface.md`: `theorem` needs `d.inv()` only, so from the return of `open` on, all
its claims hold, and the device holds the map returned. `TRUSTED.md`'s "a whole database or an error" is true, in that sense.

The code does better than its statement. Each log block of 8 databases (a header and 60), and the runs of 2 and 3, zeroed or with 4 bytes changed: 2,880 files, 1,350 refused,
1,530 opened to the last state, none to another. A random block of the log or the pages with one bit, 4 bytes or everything changed: 10,240 files, the same. Only a whole old block in
place of a new one (a drive that lied about a flush, against premise 1) gives other states: of 1,440 files 104 opened to an earlier state and 40 to one that never was.

Do: two clauses without the condition, both by reading and not proved here. `Ok`: the map is that of some image whose every block is `near` one of a
crash image; `lemma_burst` is made for it. `Err`: `Io` only after a read or write that failed, `Corrupt` only if a block read back is damaged or some outcome
is no database; that needs a ghost record in `DiskState` of failures seen, in place of the constant `faulty`.

### O1. High (cost): each `open` writes every page in use, and flushes

`check::allocator` calls `Vol::settle(hwm)`, which puts each page of the page file into the log and later back. Run (log of 1000 blocks, the
same database opened three times, nothing changed in between):

| rows of 900 bytes | pages in use | `open_known`: writes and flushes | `open` | `open` again |
|---|---|---|---|---|
| 8000 | 7 MB | 77 | 4864 | 6147 |
| 32000 | 29 MB | 291 | 21400 | 22542 |

The same at `fd6b43cb`, on one device: 79, 4866, 6149 and 293, 21402, 22544; 300 values of 100 KB: 566, 15618, 15674. About two to two and a half writes per page, at each start of a program. For 10 GB that is some 25 GB written before the first `get`, on a database that
was closed properly. `pager/interface.md` says "it costs a write per page in use that is not in the log"; it is more than twice that, as
each page goes to the log and then to the file.

The reason given is right by the model: a block nobody sealed may read as valid now and differently later. But a block that reads
as valid, on a device that is not `faulty`, reads the same each time: the writing buys only the case of a faulty device with a file of unknown
origin. Do: check without writing, and state the result by cases (not `faulty`: the map stays; `faulty`: a later read may find a page
broken and returns `Corrupt`, which `get` can do anyway). Or offer three: `open` (reads only), `open_known`, and the present one as `adopt`,
for files from elsewhere. SQLite's `quick_check` and LMDB read only.

### O2. Closed by the merge of one-file: two files that do not belong together opened without an error

Run at `af4f1937`: the log of database A, the pages of database B, both after 25 commits: `Ok`. What comes back is a whole tree that neither database ever was.
The statement allows it ("what a crash there could give"), as the pair has no name in common. At `fd6b43cb` there is one file.

### O3. Medium: merge debts at `fd6b43cb`

`phase-db-onefile` at `19b3fe90` has done the first two.

- `Err` of `Duo::open`, `Vol::open`, `Pager::open_checked` and `db::open` gives back neither devices nor past. `phase-db-lead` has `NotOpened` for that (S3).
  The new path writes more than the old one before it can fail, so it needs the clause more.
- `phase-db-onefile` is merged; the lead's `possible`, `lives` and page counts (`e59c4cf0`) are not.
- `api::open` must use the checked `open` (A3 in `api.md`), and `api::fits` is the old limit (key and value within `MAX_ENTRY`): `put` would go on refusing
  the long values that the pager now takes. It should be `big::fits`.

### O4. Low: `faulty` stops at `TreeKv`

`get`, `scan` and `seek` of `TreeKv` now say `Err ==> faulty`, as `ensures` of the implementation. `Mvcc` and `TxnDb` are written against the trait
`Kv`, which does not say it, so nothing above can use it. Do: `faulty()` in the trait. Owner: `phase-db-lead`.

### O5. Low: small logs

`create` with a log of 1 to 3 blocks fails, and `open` of such devices says `TooBig` or `Corrupt`: consistent. At `af4f1937`, with 4 or 5 blocks `create` succeeds, 8 of 50
commits of one 500-byte entry do too, and the rest fail for good: a split does not fit the log. Nothing tells the caller. Do: a
least size at `create`. Owner: `phase-db-lead`.

### O6. Low: the format changed and its name did not

`fd6b43cb` puts a byte 0 or 1 before each value. The header still says `vdbfile1`. By reading: in a file written by `7dc9f423`, opened now, a value that
begins with a byte 0 silently loses that byte; other values make it `Corrupt`. No such file is in use. But the rule should start here: another layout, another number.

### O7. Low: `BigTree::scan` lost a bound

`BTree::scan` now says that a batch is at least a quarter of a page unless the range ends; `BigTree::scan` only that it is not empty. So "a scan of `b` bytes takes
`b / MIN_FILL + 2` batches" is not a consequence for the tree the pager uses. Its `reads` are bounded on `Ok` only. A batch of long values is loaded
whole: 30 entries of 2^30 bytes are 30 GB in memory, which the interface says in other words.

### O8. Low: a long value must fit the log

A value of 5 MB with a log of 1000 blocks: `write` says nothing, `commit` says `TooBig`. Stated in `pager/interface.md`. It makes K9 and exec X5 weigh more.

### O9. Closed: over the ceiling on some seeds

`db/verify.sh` failed on two pushes: at `fd6b43cb` `BTree::scan` passes 12,000,000 and does not verify on seed 0 (`take_range`, `lemma_enc_cell_at` above 8,000,000);
at `7de86731` `TreeKv::open` has 9,259,108 on seed 3. `5b6b69ce` passes on 5 seeds. One seed while working hides this.

## Mutants

One at a time, one seed. Every one fails a proof. The tree check without the least fill, equal depth of the children, the order of the keys, or the mark on a page already
taken; pages unaccounted for accepted; page 0 not compared with what we would write; the pages in use not written back (O1: needed by the
statement as it is); `dbkv::db::open` always `Err(Corrupt)`. In `chain` and `big`, too: a chain that
meets a page twice; a last page with a link; bytes after the end; an old value whose pages are not freed; a `free` left out.
