# Review of phase-db-onefile: one device

At `7dc9f423`: `disk/src/{part,log,page,wal}.rs`, `pager/src/{duo,vol,pager,kv}.rs`, `kvdb/src/db.rs`. It builds, its tests pass, and it verifies on one seed.
Worst first; the owner is `phase-db-onefile` unless said.

**Again at `19b3fe90`**, with the lead's `e59c4cf0` and `phase-db-open` merged; 5 seeds pass for `btree`, `pager` and `kvdb`. F2, F4 and F5 are closed: `open` has no precondition, its
`Err` has a cause, gives the device back and leaves it no worse; `reopens` has an outcome; the devices of F5 are refused (`Corrupt`). F1 is half closed: `none_worse(dev@, device(&d))`
says that the trace is no shorter and the state no worse, so a run with a short trace is out; that it begins with the old one is still not said. F3
stands. This tip is the best base for the next integration. O1 of `open.md` stands on it, with the same counts.

**At `30286a93`** (page table, cache, longer files, group commit; `api`, `shared` and `session` on one device): full `db/verify.sh`, 5 seeds, passes. Group commit is well stated: `Kv::synced`, `leaves`
and `waiting() == 0` say exactly what a crash takes back, and `theorem`'s last clause got the condition it needs. `lemma_grown` is the right claim about a longer file. In memory, 2000 commits cost 4012 flushes, with
`commit_lazy` and one `sync` 18. New findings are F6 to F9. On it A1, A6, O1 (4,849 and 6,127 writes at two opens of 7 MB) and X3 (800 rows, 10 s) stand.

**Verdict.** Right, and it makes the claim easier to read: the past is `device(d).trace`, the premise's own record, not a list the code
keeps. `Part` with `steps` and `lemma_apart` is the known way (GoTxn's shared disk). It closes K7.5 (two files that do not belong
together) and **K4**: `theorem` now speaks of `device(d).media`, dead or not.

## Findings

### F1. Medium: `open` and `create` still do not say that the database is on the device they were given (K6)

`open`'s clause about crashes is over `dev@.trace.len() <= k < device(&d).trace.len()`. Nothing says that `device(&d).trace` begins with `dev@.trace`, nor even that
it is longer. Run (from the statement): an `open` that returns a database on another device whose trace is
short: the range is empty, and the clause holds of nothing. The code cannot do that, but this is where one device should have paid: `dev@.trace.is_prefix_of(device(&d).trace)`, and the same for
every call from `a` to `b`. `disk::steps` has it below; `TreeKv` and `Kv` keep only `hist()`. `api`'s `threads.md` asks for the same.

Do: the prefix in `Duo`, `Vol`, `Pager`, `TreeKv` and `db::open`, `db::create`.

### F2. Medium: `Err` is still silent (K1, K3)

`Duo::open` gives the device back with an exact clause (`steps` on `Err`, `Io ==> faulty`, `Corrupt ==> faulty` for a file that was good). `Vol::open` drops both:
`Err((WalError::Corrupt, _)) => return Err(DbError::Corrupt)`. So the run of K3 stands on this branch (power fails, `open` fails with `EIO`, power
fails again: nothing is claimed). And `dbkv::db::open` that always returns `Err(Corrupt)` verifies. The lead has the answer for two devices (`NotOpened`), `phase-db-open` for `Err ==> faulty`: both
are lost if this branch wins the merge of `vol.rs`.

Also `create`: `Err` says nothing. That is fair for the contents and not for the reason (`log >= n` gives `Full`).

### F3. Low: the header is one block that nothing repairs, and it is rewritten at each `open`

Block 0 holds the log's length, the only thing needed to find the rest. It is written at `create`, and **again at each `open`** with the same bytes
(`find_head` calls `put_head`). By the premise that is safe: a crash leaves each byte old or new, and they are equal. On a drive that can lose a
sector while rewriting it (named in `TRUSTED.md`, premise 3) each `open` puts the whole database at stake. The reason in the code, "the read may have
mended what the medium has lost", is a fair one too. Do: a second copy, written after the first is flushed (`block-loss-premise`), before the
format is called stable.

### F4. Low: nobody can say "not worse than nothing" (S2, S3 of the lead)

`phase-db-lead` has since proved that each recorded moment has an outcome (`possible`), and changed `steps`. This branch has its own `steps` users.
Until merged, `reopens` can hold here of an image without outcomes, as far as a reader can see (K5).

### F5. Low: `create` with no room

`create(dev, log)` takes any `log` below the number of blocks. Runs, log of 5 blocks: a device of 6 or 7 blocks gives `Err(Full)` after
the header is written. Opened after that, against the contract, the one of 6 panics and the one of 7 returns `Ok`. The checked `open` of
`phase-db-open` ends that. Do: refuse before the first write; write the header last, as `pager/interface.md` says it is ("last thing in `create`": it is
written before the first commit).

### F6. High: closing the database loses the commits that wait for a `sync`, without any crash

`commit_lazy` now leaves the record in the process's memory. Nothing writes it when the database is dropped, and there is no `close` that says so. Run on a real file with
`db-guard`: 50 transactions `commit_lazy`, all `Ok`; the last clone is dropped; the file is opened again:

| before the drop | entries found |
|---|---|
| nothing | **0** of 50 |
| `sync` | 50 |

No statement is broken: all of them speak of what is on the device. The prose is: "a crash takes back the `waiting()` newest commits" (`txn/interface.md`). An orderly end does too, and so does a plain `exit`, where other databases that delay only the flush
have already given the bytes to the OS. Until this push `commit_lazy` was durable at once, so no caller has met it.

Do: `db_guard::Inner::drop` syncs before it closes, with a `close() -> Result` for who wants the error; the same words at `commit_lazy` in
`api`, `shared` and `db-guard`: "lost when the process ends, however it ends, unless a `sync` came after".

### F7. Medium: it does not merge with the lead, and both sides are needed

`git merge-tree` of `0042b5c7` and `30286a93`: 23 files in conflict, `seams.rs`, `txn/src/db.rs` and four files of the pager among them. Each has what the other lacks:

- lead: `faulty` and `fits` in `Kv`, `has_room`, `Room` and `work` in the pager; `steps(dev@, device(&d), ..)` at `open`, which closes F1; the reviews;
- here: `append` and `sync` for `apply`, `synced`, `waiting`, `table`, `cache`, `grow`.

To look at when merging: `Kv::append` must keep `r is Err ==> faulty || !fits(ws)`. It can: `Vol::append` refuses only what an empty log cannot take, and makes room otherwise.

### F8. Low: `vstd`'s lock is now under the theorem for one thread

`cache` keeps its pages in a `vstd` `RwLock`, and `Vol::read` rests on what the lock promises. So A4 of `api.md` is no longer about threads only: `TRUSTED.md` needs the line for
every user, and its "the code neither loops forever" is no longer true of `get` (`acquire_write` is a loop without a proof that it ends; here nobody can hold the lock meanwhile, as `cache` never calls the device under it).
Two more lines are missing there: `FileDisk::grow` (that it leaves the old blocks alone is trusted), and "a fixed size" in premise 5 means during one life.

### F9. Low: what `lemma_held` counts

"No more pages are in memory than the log has blocks" counts the table. The records that wait for a `sync` are in the log's buffer too, 4,100 bytes for each page: up to twice the claim, by reading. And "`commit_lazy` touches
the device only when the log is full" is stated for `Kv` and the pager (`!flushed ==> hist` the same); `TxnDb` and `api` do not say it.

## Mutants

One at a time, one seed. Five fail a proof: pages that begin one block early, on the log; a header not flushed at `create`, or not written; no flush before the header
is read; a checkpoint that does not flush. One verifies: F2.

At `30286a93` six, all fail a proof: a `sync` of `Mvcc` that calls nothing; one of `Vol` that says `Ok` and does nothing; an `append` that hides that it flushed; room made
without a sync; a cache that keeps changed pages; one that answers with another page of the set. A seventh, `commit_lazy` that flushes each time, broke a
proof on the way and says nothing about F9.
