# Review of db/kvdb and of dbkv::db::theorem

At `a932c653`: `phase-db-lead`, `phase-db-review` and the merge repair of `phase-db-api` (`0e6ee0a1`; the lead has the same in `fb71af9d`).
Nothing outside `docs/db/reviews` is changed here. Each finding has a run and the branch that owns the fix. Worst first.

**Verdict.** What `theorem` says is right, and it is not vacuous: every moment with well-formed media has an outcome (K5). No bug was found
in what it covers. What it does not cover is larger than its prose suggests: whether a database can be opened at all, what is known
once a call has failed, and anything after SQL ran. How it was checked is at the end.

## Where each finding stands

Against `phase-db-lead` at `06ac19e8` and the other branches' tips (`api.md`, `exec.md`, `open.md`, `onefile.md`, `session.md`). The text below is as written at `a932c653`.

| | stands? | |
|---|---|---|
| K1 | half | `phase-db-open`, `phase-db-onefile`: `open` fails only for a reason. `begin`, `commit` and reads may still fail for none |
| K2 | closed for SQL on the lead | `SqlMap::finish`; `Sql::theorem` is T4. `Handle` stands |
| K3 | closed on the lead | `NotOpened`, none worse; on `phase-db-onefile` too. Not on `phase-db-open` |
| K4 | closed by one-file | `theorem` there speaks of the device, dead or not. Yes on the lead |
| K5 | closed on the lead | `possible`, and `reopens` with an outcome |
| K6 | half | the past of the device handed in is still not said to go on: onefile F1 |
| K7 | yes | 1 to 5 are asked in `open-questions.md`; 6 to 8 are neither there nor in `TRUSTED.md` |
| K8 | mostly | page reads of `get`, `seek`, `scan` and pages changed per write are counted in the pager; nothing above it, nothing on `commit` |
| K9, K10 | yes | |
| K11 | mostly closed | `TRUSTED.md` lists `dbkv::db` and `lives`; one-file shortens the chain |
| K12 | new | |

`spec.md` against the same: S1 proved (`lives::theorem_lives`, any number of lives, and `example::three_lives` runs it; a crash inside `create` is not covered), S2, S3, S6 and S7
closed, S4 asked of the owner, S5 corrected in words and closed by `phase-db-open`, S8 closed but for reads that may return `Conflict` or `Full`.

**Again at `0042b5c7`**, the lead with one device, the checked `open` and causes for errors; full `db/verify.sh`, 5 seeds, passes. The causes are the right form, and close part of K1, K8 and K10, S8 and O4 for a user of `TxnDb`: reads fail only
if `faulty`, `begin` only when all ids are used, a commit only for `Conflict`, `faulty`, or `!has_room`. `begin` always `Full` and `Mvcc::get` always `Read` no longer verify. `open` and its `Err` say `steps(dev@, ..)`, the device's past goes on: K6 and F1
are closed there. What is left:

- **R1. Medium: the causes stop below the API.** `kvdb/src/api.rs`, `shared.rs` and `session.rs` have neither `faulty` (but at `open`) nor `has_room`. Run: `Database::begin` always `Err(Full)` and `Database::get` always `Err(Read)` still verify (155 verified, 0
  errors). A2 stands. Do: the two clauses in `api`, then in `shared::Txn` and `Sql::run`.
- **R2. Medium: `has_room` promises little, and no program can ask.** `work1` counts `5 * lg(n) + 6` pages and more for each write, as if no two writes met in a page. With 8,000 entries of 900 bytes and a log of 1,000 blocks it promises room for
  14 inserts; the run took 795 in one transaction and refused 892. So for the 15th to the 795th write a `TooBig` breaks no statement. It is a true bound and an honest one, but there is no `fn` that computes it, `interface.md` does not
  name it, and the errors are not told apart (`TooBig`: a smaller transaction helps; `Full`: a longer file does). Do: `fn room_for(t) -> bool`, which the caller can ask before it commits, by counting the pages (this would answer K9 and X4 too); a clause for each error.
- **R3.** A1, A6, O1, Q1, X3 and K12 stand, all without a change in the code they speak of.
- `phase-db-onefile` at `30286a93` is not in it: F7.

**Again at `0f66b573`** (full `db/verify.sh`, 5 seeds, passes): `api` passes the causes on, `create` has one (`too_small`), a commit's writes and flushes are counted in the pager, and a seek past a transaction's own deletes walks by leaves. R1 is closed for
`api`: both mutants now fail a proof. K8 is closed down in the pager. F5 is closed. Left or new:

- **R4. Medium: `FileDisk::open` reads the whole file twice**, once past the cache and once through it (`cache_is_true`). Run, one entry in the database: a file of 64 MB reads 128 MB, one of 1 GB reads 2 GB (1.2 s here, on a fast disk). It is the size given to `create`, not
  what is used, so `open_known`, and the claim that `open` "reads every page in use", are beside the point for a program. What it buys is real: a premise of `TRUSTED.md` ("must not be opened again before those pages are dropped") becomes an error.
  `TRUSTED.md` does not say so yet, nor that other systems than Linux still have the premise. Do: compare a block when it is first read, or only the header, the log and the pages in use; or read with `O_DIRECT` and compare nothing.
- **R5. Medium: the walk reads values nobody asked for.** `chunk` loads all values of a leaf, long ones too. Run, 40 values of 1 MB in the page file: a `seek` reads 490 blocks; after the transaction deleted that one entry, the same `seek` reads **8,330**. With values
  of 2^30 bytes that is a leaf full of them in memory, for one answer. Deleting such rows one at a time by `seek` does it each time. Do: a chunk of keys, and the value of the one entry that is returned.
- **R6. Low: `DROP TABLE` is still quadratic**, by leaves now: 400, 800, 1600, 3200 rows in 0.05, 0.13, 0.47, 1.9 s (800 rows took 8 s). X3's cure, to go on from the deleted key, is still the right one, and avoids R5 there.
- **R1, the rest.** `shared::begin` always `Err(Full)` verifies; `shared` and `session` have no causes but at `open`.
- R2, R3 (but for X3 and K12, above) and F7 stand.

**What the lead must bring together** (as seen at `06ac19e8`), in the order of what is lost if forgotten: `phase-db-onefile` at `19b3fe90` (it has the checked `open`, `NotOpened` and long values) under `api`, `shared` and
`session`; `api::open` and `Sql::open` on the checked one; `api::fits` with the new limit; `faulty` in the trait `Kv`; the committed state in `past` (`api.md` A1).

**First to fix**, over all reviews: `DROP TABLE` (X3, K12), writes at each `open` (O1) and the file read twice before (R4), values read for nothing (R5), `lemma_power` (A1), limits met only at COMMIT (X4, X5, K9), conflicts between any two writers (Q1), commits lost at an orderly end (F6) and the hang in `db-guard` (A6): both small, do them first.

## Findings

### K1. High: "can be opened" is not claimed. An `open` that always fails satisfies every statement

`theorem`: "the devices found afterwards can be opened". `open`'s `ensures` speaks only of `Ok`. Run: replace the body of
`dbkv::db::open` by `Err(DbError::Corrupt)`: the crate verifies. So do each of these, alone:

| implementation | verifies |
|---|---|
| `open` always `Err(Corrupt)`; `create` always `Err(Io)` | yes |
| `commit_lazy` always aborts with `Corrupt` | yes |
| `begin` always `Full` | yes |
| `Mvcc::get` always `Err(Read)` | yes |

A database that answers nothing is safe, and nobody would call it one. The facts exist one layer down: `Wal::open`, `PageStore::read` and the
others prove `Err ==> faulty` (or not a log). `Duo` drops them, and `faulty` occurs nowhere above `db/disk`. `architecture.md` does list
"a healthy disk never returns `Err`" as not claimed; the prose of `theorem` says otherwise.

Do: carry `Err ==> log.faulty || file.faulty || <the size that was exceeded>` up through `Duo`, `Vol`, `Pager`, `TreeKv`, the `Kv` trait and
`TxnDb`. Then `theorem` can say: on devices that do not fail, `open` returns `Ok`. Until then, "if it opens, then to a state ..".
Owners: `phase-db-onefile` (`duo`), `phase-db-open` (`vol`, `kv`), `phase-db-lead` (`pager`, the seams, `txn`, `db.rs`).

### K2. High: after SQL ran on a transaction, no verified caller can commit it

`SqlMap::new(&mut db, t)` borrows the database. No `ensures` ties `*final(db)` to the map, and the fields are private. Run:

    let t = db.begin()?;
    { let mut m = SqlMap::new(&mut db, t); m.put(k, v)?; }
    db.commit(t)            // requires db.inv(): not provable

The same with `Handle` (`txn/src/handle.rs`): its `new` does speak of `*final`, and the operations of `KvTxn` do not keep that. The compiled
code works; the theorem over the whole stack (T4) cannot be stated. `SqlMap::base` (on `phase-db-exec`) gives the frame, and still
nothing about `*final(db)`.

Do: let the map own the database and give it back (`into`), or add a prophetic field to the contract that every operation keeps.
Owners: `phase-db-exec` (`map.rs`; `sql.rs` in its `sql-session`), `phase-db-lead` (`handle.rs`).

### K3. High: a failed `open` still has no clause (S3), and it is the call most likely to fail

Run: the power fails; `open` rewrites half the log and gets `EIO`; it returns `Err(Io)`; the power fails again. Is the database there?
`Wal::open` proves that it is. `Duo::open`, `Vol::open`, `Pager::open`, `TreeKv::open` and `db::open` consume the devices, and their `ensures` hold
nothing for `Err`. The same for `Err` after a complete recovery, when reading page 0 fails (`Pager::open`: `vol.read(0)?`). So
"a crash while this runs leaves devices that are no worse", in the prose of `open`, is proved only if `open` returns `Ok`.

Do: on `Err`, give back the moments passed through, with the clause `Ok` has. With one device passed as `&mut` (one-file) the trace is in
the caller's hand, and the clause can stand outside the `match`. Owners: `phase-db-open`, `phase-db-onefile`; then `db.rs`, `phase-db-lead`.

### K4. Medium: `theorem` says nothing of the devices after `Err(Io)`

`!d.dead() ==> past(d).last() == devices(d)`. Run: `commit` gets `EIO`; the database is dead; the power fails. `theorem` speaks of
`past(d).last()`, and nothing says that this is what the devices hold. That is the one case where a crash is next for sure.

The fact is there: with `past.last() == now()` in `Duo::inv` also when dead, `db/pager` verifies as it is. Do that, and drop `!dead ==>` from
`lemma_devices`, `lemma_past` and `theorem`. Owners: `phase-db-onefile` (`duo.rs`), `phase-db-open` (`vol.rs`, `kv.rs`), `phase-db-lead`.

### K5. Medium: a reader cannot see that `reopens` is not vacuous

`reopens(n, ok)` is "every outcome is a database that satisfies `ok`". It holds of an `n` without outcomes, and nothing exported says there is
one. There always is: proved in scratch over `db-disk` and `db-pager` in about 60 lines, rlimit 4:

- `db/disk/src/wal.rs`: `wal_good(img) ==> exists|rs| recovers(img, rs)`. With `good_to(img, t)`, let `u` be the least block that is not `set`;
  `u <= t`, the blocks `0..=u` are valid, and their payloads are a log that `img` `holds`.
- `db/pager/src/vol.rs`, `kv.rs`: for media that are `wf`, `outcomes(m)` and `recovers_to(m)` have an element (the one of `m.log.cur`, `m.file.cur`).

Do: add them, and `exists|s| recovers_to(n).contains(Some(s))` to `reopens`. This also closes S2 for the pager.
Owners: `phase-db-onefile` (`wal.rs`), `phase-db-open` (`vol.rs`, `kv.rs`), `phase-db-lead` (`db.rs`).

### K6. Medium: `open` and `create` do not say that the database is on the devices they were given

No clause relates `past(&d)[0]` or `devices(&d)` to `log@`, `file@`. Run: an `open` that reads the devices and goes on with others that hold a
copy. All statements hold, and the files the caller passed never change again. `TreeKv::open` cannot do that, as `D` is abstract, but
no statement says so. Do: `past(&d)[0]` is the state handed in, followed by the trace. With one-file this is
`final(dev)@.trace` extending `old(dev)@.trace`, for free. Owner: `phase-db-onefile`.

### K7. Medium: premises that are used and not in `TRUSTED.md`

None of the five in S4 has been added:

1. After a crash the contents are settled: two reads of a byte that was in flight agree.
2. A crash changes neither the size of a device nor which file has its name.
3. `crashes_to` itself: the next process finds one of the contents the model allows.
4. Wider silent damage, lost and misplaced writes do not happen (rather than: are noticed).
5. The two files belong together. (Ends with one-file.)

And three more:

6. **A write that fails changes at most its own block.** `Disk::write` promises it, and the proofs need it (P6 below).
7. **A process that ends counts as a crash, and so does dropping a dead handle.** `reopens` is about `crashes_to`. After `Err(Io)` the
   documentation says to open again in the same process: that the new handle finds an image `crashes_to` allows is an assumption about the
   adapter (`POSIX_FADV_DONTNEED`), named under "The adapter" as a duty, not as a premise of the theorem.
8. **An allocation that is too large ends the process and does not return.** `Vec` panics with "capacity overflow" beyond `isize::MAX` bytes. "An
   allocator that aborts" covers it only if a panic is a crash too; with unwinding, `Db` is dropped and the program goes on. That is
   sound for a program that reopens, and should be said.

The text proposed in S4 still fits. Owner: `phase-db-lead`.

### K8. Medium: calls that cost more than O(d + log n)

Not one cost is stated above `dbtree`: `ghost_reads` and `ghost_writes` are dropped by the callers. A `TreeKv::get` that first scans the
whole database verifies. The code as it is, `n` keys, `P` pages in the file, `d` operations in the transaction (measured with the devices of
`tests/crash.rs`, release build):

| call | cost | run |
|---|---|---|
| `commit` that finds the log full | `O(P)` steps and one write per page in the log | 3000 one-row commits, log of 1000 blocks: median 6 device operations, worst 373 |
| `write`, keys descending | `O(d)` moves each: `Batch::put` keeps a sorted `Vec` | 80000 in one transaction: ascending 9 ms, descending 4717 ms (40000: 863 ms) |
| `get`, `seek`, keys descending | the same in `ReadSet::add` | 20000: ascending 934 ms, descending 1408 ms |
| any call on a transaction | `O(open transactions)`: `find` walks the table, and the entry is taken out and put back | 1000 `get`s: 41 ms with 1 open, 65 ms with 10000 |
| a read in an old snapshot | every version since the snapshot is looked at | by reading (`Mvcc`, T5) |
| `commit`, validation | read ranges times the commits since `begin` | by reading (`stale`) |
| `Kv::scan` | one descent per leaf: `O(d / leaf * log n)` | by reading |
| a page read | the device, a CRC and a 4 KB copy each time: no cache of clean pages | 41 us per `get` on a device in memory |
| `open` | `O(P)` memory, 24 bytes a page twice, and the whole log rewritten | by reading |

The descending writes are the one to fix first: a program that deletes its newest rows does that. The rest is `page-table` and `costs`.
Owners: `phase-db-lead` (`txn`), `phase-db-open` (`vol`).

### K9. Medium: an entry that does not fit costs the whole transaction, and is noticed at commit

`TxnDb::write` takes any key and value; `commit` says `TooBig`, and the transaction is gone. Run, through SQL: insert row 1, insert a row with a
TEXT of 1010 bytes (`Count(1)`), select (two rows), commit: `TooBig`, and row 1 is lost too. More in `exec.md`. `api.rs` checks in
`put`: right, and it should be in `TxnDb::write`, for all callers. Owners: `phase-db-lead`, `phase-db-exec`.

### K10. Low: errors without a cause

- `commit`: `Err(Read)`, `Err(Corrupt)`, `Err(Full)` and `Err(TooBig)` have no condition; only `Conflict` has one (`overtaken`).
- By their contracts reads may return `Conflict` or `Full` (S8). `api.rs` maps both to `Read`, which a caller cannot tell from a bad disk.
- `get` does not say that `past(d)` is unchanged, only that `hist` is. So "a read writes nothing" is not a consequence.

Owner: `phase-db-lead`.

### K11. Low: the list of what a reader must read is not complete

"The specifications as the claim" leaves out `dbkv::db`, which has the claim: `past`, `devices`, `crashes_to`, `reopens`, `recovers_to`. `devices` and `past` go
through nine closed functions (`TxnDb::store`, `Mvcc::kv`, `TreeKv::devices`, `Pager`, `Vol`, `Duo::now`, `Wal::disk`, `Log::disk`, `PageStore::disk`), so
that they mean what their names say is itself read in the code. `recovers_to` may stay opaque: it is used only between `theorem` and `open`,
if K5 is stated. Owner: `phase-db-lead`; one-file removes most of the chain.

### K12. Medium: `seek` past a transaction's own deletes costs a descent for each

`seek_over` starts at the asked key and, for each entry the transaction deleted, asks the store again: `k` deletes, `k` descents, for one
answer. Run: take the first entry and delete it, `n` times in one transaction (a queue; `DROP TABLE`, `exec.md` X3): 2000 small rows take 34 s,
quadratic in `n`. T5 as written ("O(d + log n)") does not hold of a `seek` that returns one entry. Do: walk store and write set side by side with one cursor,
which costs a descent per leaf; at least say `O(k log n)` in the `ensures`. Owner: `phase-db-lead`.

## A reader with only TRUSTED.md

What someone writes down who opens only the files that list names, and what is so:

| the reader's claim | so? |
|---|---|
| committed transactions are strictly serializable, in commit order; read-only ones at their snapshot | yes |
| after a crash: all synced transactions, a prefix of the others, none in part | yes |
| the database opens again after a crash | no: K1 |
| a crash during recovery does no harm | if that `open` returned `Ok`: K3 |
| over any number of crashes nothing synced is lost | follows (S1), is not written down |
| any file this database wrote can be opened | not after a crash in `create`: S5 |
| all damage is noticed | no, and the list does not say so: K7.4 |
| the SQL semantics is what runs on it | not yet joined: K2 |

## spec.md, finding by finding

| | holds? | |
|---|---|---|
| S1 | half | The theorem exists. Two lives follow from the public `ensures` (checked: `theorem`, crash, `open`, crash at any moment of it, `open`: the state is `crash_consistent` with the first life). No lemma says so. Write it for a sequence of lives. Lead |
| S2 | yes | `seams.rs` is unchanged: `durable` and `atomic` hold of `seq![ISet::empty()]`. No harm to `theorem`, which speaks of devices, given K5. Lead |
| S3 | yes | K3 |
| S4 | yes | all five; K7 |
| S5 | yes | `open` requires that no outcome is `None`. After a crash in `create` no caller has that. `phase-db-open` has it as its task |
| S6 | no | `crash_consistent` names the current state, and `lemma_crash_exact` says when it is exact |
| S7 | no | builds. But `phase-db-exec` has the same mistake again: `exec.md` X1 |
| S8 | partly | `DbError::Read` exists. The prose of `serial.rs`, its unused `serial`, `serial_end`, `lemma_after_writes`, `KvTxn` without `seek`, and reads that may return `Conflict` remain |

## How this was checked

**Mutants.** Ten or more places broken in each layer, one at a time, in a scratch copy, one seed. Every one fails a proof (numbers: how many).

- `disk` (11): each of the five flushes of the log left out; the flag set by the first write of a batch's end; the page checksum ignored; no flush
  when pages are opened; a device used after a failure; the buffer kept over `sync`; an append past the end.
- `btree` (10): a merge that leaks a page; a split that drops the right half; a root that shrinks and leaks; a new root not written; a scan that
  stops at the first leaf; the wrong child; underfull pages left; long keys accepted; a split key from the wrong half; `get` off by one.
- `pager` (13): the log emptied before the page file is flushed, or first; a page left out of a checkpoint; a commit without `sync`, with half its
  pages, or without page 0; `free` that leaks; a page allocated twice; a rollback that keeps the allocator, or none; no replay; a moment left out
  of `past`; the wrong end of a leaf from `seek`.
- `txn` (12): no validation; `get` or the gap of a `seek` not in the read set; reads of the newest version; own writes missed; versions dropped
  that a snapshot reads; `Conflict` without cause; an undo record left out; `Io` reported as an abort; a dead store used; versions compared
  one too late; a commit without `sync`.
- `kvdb` (4): `put` that deletes; `delete` that does nothing; an error hidden; `theorem` without the crash lemma. The crate has no more to break.

**The premise.** Each clause of `Disk` removed or weakened in turn; the errors are in `db/disk`, as the layers above see only its contracts.

| clause | errors in `db/disk` |
|---|---|
| read: `Err` only if `faulty`; exact if not `faulty` | 2; 2 |
| read: damage in at most 4 consecutive bytes (5 instead; none stated) | 2; 2 |
| write: `Err` only if `faulty`; `faulty` constant | 6; 6 |
| write: a failed one touches its block only; size constant; each state in `trace` | 5; 5; 5 |
| flush: durable | 7 |
| flush: `Err` only if `faulty`; a failed one loses nothing durable; size constant; each state in `trace` | 7; 6; 6; 6 |

All are needed by `db/disk`. The clauses on `faulty` are needed only for its own statements about `Err`; `theorem` stands without them, since
nothing above `db/disk` mentions `faulty`. They earn their place once K1 is done. `open`'s and `create`'s `requires` are each needed too.

**Looked for and not found**: phantoms; a read that misses its own transaction's writes; an order that contradicts real time; a crash between
commit and sync that shows half a transaction; an outcome of a crash in `open` that a crash before it could not have; a `Conflict` that
is not one; a hypothesis of `theorem`, `lemma_power_in_call` or `lemma_power_in_commit` that a caller of `TxnDb` cannot meet.
