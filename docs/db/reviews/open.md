# Review of phase-db-open: open any file

At `af4f1937`: `btree/src/check.rs`, `pager/src/{check,vol,kv,pager}.rs`, `kvdb::db::{open, open_known}`. Worst first; the owner is `phase-db-open` unless said.

**Verdict.** The statement is the one that was missing: on devices that do not fail, `open` returns `Err` only if some outcome of the
crash is no database, or a size is out of range. So a healthy database opens: the first half of K1 is answered, and an `open` that always
fails no longer verifies. The check is exact in both directions (`check::tree`: what it accepts `holds`, and it accepts whatever does). `any.rs`
tests it well.

## Findings

### O1. High (cost): each `open` writes every page in use, and flushes

`check::allocator` calls `Vol::settle(hwm)`, which puts each page of the page file into the log and later back. Run (log of 1000 blocks, the
same database opened three times, nothing changed in between):

| rows of 900 bytes | pages in use | `open_known`: writes and flushes | `open` | `open` again |
|---|---|---|---|---|
| 8000 | 7 MB | 77 | 4864 | 6147 |
| 32000 | 29 MB | 291 | 21400 | 22542 |

About two and a half writes per page, at each start of a program. For 10 GB that is some 25 GB written before the first `get`, on a database that
was closed properly. `pager/interface.md` says "it costs a write per page in use that is not in the log"; it is more than twice that, as
each page goes to the log and then to the file.

The reason given is right by the model: a block nobody sealed may read as valid now and differently later. But a block that reads
as valid, on a device that is not `faulty`, reads the same each time: the writing buys only the case of a faulty device with a file of unknown
origin. Do: check without writing, and state the result by cases (not `faulty`: the map stays; `faulty`: a later read may find a page
broken and returns `Corrupt`, which `get` can do anyway). Or offer three: `open` (reads only), `open_known`, and the present one as `adopt`,
for files from elsewhere. SQLite's `quick_check` and LMDB read only.

### O2. Medium: two files that do not belong together open without an error

Run: the log of database A, the pages of database B, both after 25 commits: `Ok`. What comes back is a whole tree that neither database ever was.
The statement allows it ("what a crash there could give"), as the pair has no name in common. That ends with one file (`one-file`);
until the merge `TRUSTED.md`, whose last section now says "Nothing is trusted", should keep the sentence about pairs.

### O3. Medium: merge debts

- `Err` of `Duo::open`, `Vol::open`, `Pager::open_checked` and `db::open` gives back neither devices nor past. `phase-db-lead` has `NotOpened` for that (S3).
  The new path writes more than the old one before it can fail, so it needs the clause more.
- `phase-db-onefile` has rewritten `vol.rs`, `kv.rs` and `pager.rs` for one device; `settle`, `open_checked` and `faulty` must be done again there.
- `api::open` must use the checked `open` (A3 in `api.md`).

### O4. Low: `faulty` stops at `TreeKv`

`get`, `scan` and `seek` of `TreeKv` now say `Err ==> faulty`, as `ensures` of the implementation. `Mvcc` and `TxnDb` are written against the trait
`Kv`, which does not say it, so nothing above can use it. Do: `faulty()` in the trait. Owner: `phase-db-lead`.

### O5. Low: small logs

`create` with a log of 1 to 3 blocks fails, and `open` of such devices says `TooBig` or `Corrupt`: consistent. With 4 or 5 blocks `create` succeeds, 8 of 50
commits of one 500-byte entry do too, and the rest fail for good: a split does not fit the log. Nothing tells the caller. Do: a
least size at `create`. Owner: `phase-db-lead`.

## Mutants

One at a time, one seed. Every one fails a proof. The tree check without the least fill, equal depth of the children, the order of the keys, or the mark on a page already
taken; pages unaccounted for accepted; page 0 not compared with what we would write; the pages in use not written back (O1: needed by the
statement as it is); `dbkv::db::open` always `Err(Corrupt)`.
