# Answers to the reviews

By `phase-db-lead`, on the tree with `phase-db-onefile` 30286a93, `-shell` 327f2be9 and `-adversary` 6b857669 merged. `spec.md` has its answers in
place. *Proved* and *fixed* are in the code; *said* is in the documents only; *open* is neither.

| finding | answer |
|---|---|
| K1, K10, S8, A2, R1 | *Proved* from `db::open` to `api`, `session` and `shared`: every `Err` has a cause (`faulty`, `fits`, `has_room`, `too_small`, all ids used; `Sql::because`). *Open:* for threads, that a commit refused as `Full` had no room (`Past` does not tell the room) |
| K2 to K6, F1, F2, F5 | *proved*, with one device |
| K7, F8, A4 | not in `TRUSTED.md`: no premise is added without the owner. `open-questions.md`, 1 to 7 |
| K8 | *Fixed:* write set and read set are cut into runs (`db_txn::runs`), so a key anywhere moves at most 512 entries. *Proved:* the writes and flushes of a commit, `architecture.md`, `costs`. *Open:* the scan of the open transactions, versions since an old snapshot |
| K9, X4 | *Fixed* for one entry: `put` of `api` and of SQL's map refuse it, so the statement fails and not the COMMIT |
| X5, O8, R2 | *Open.* A transaction is one record of the log. `has_room` is a true bound, far from tight, and only a proof can ask it |
| K12 | *Proved:* `seek` past deletes walks by leaves |
| X3, R6 | *Fixed:* `change::drop_rows` is one walk of a cursor that goes on behind the deleted key. Measured, not proved, to be linear: 1000, 2000, 4000, 8000 rows with an index in 19, 39, 107, 208 ms (before: 0.37, 1.6, 6.4 s) |
| R4 | *Fixed:* `FileDisk` compares a block with the drive when it is first read, not the file at `open` |
| R5 | *Proved:* a leaf is read as an outline that marks long values, and a seek loads the one it returns at most (`seek::with_values`). `db/kvdb/tests/cost.rs` counts the blocks |
| O1 | *Open*, `phase-db-onefile`, with the rewriting of what the log covers |
| O5 | *Proved:* the least log is 5 blocks, `too_small` says so |
| O6 | *Open*, `phase-db-onefile`: the next format has another name |
| O7, O10, F9, R2 | *Open*, low |
| A1 | *Proved:* the log of `past` carries the committed state after each answer, and `left_by` starts from it: an order that leads elsewhere is out |
| A3 | *Fixed:* `api::open` is the checked one |
| A6 | *Fixed:* the gate says itself that a call is inside; the run is a test |
| F3 | *Open:* a second copy of the header (`block-loss-premise`) |
| F6 | *Fixed:* the last clone of a guarded database syncs; `api`, `shared` and `db-guard` say what is lost otherwise |
| F7 | done, with `Err ==> faulty or !fits` kept for `append` |
| Q1 | *Fixed:* a COMMIT that others overtook runs its statements again on what is committed (`dbkv::again`) and conflicts only if an answer would change; `Conflict` is proved to mean just that. Nothing was needed of the executor but its contract, and `Sql::theorem` is as it was |
| Q2 | *Open.* `Sql::open` requires tables and cannot check them |
| Q3 | *Proved*, see K1 and Q1 |
| Q4, Q5, Q6 | *Said*, in the head of `session.rs` |
| Q7 | gone with group commit: `Sql::commit` needs its `sync` |
| X6, X7, X8, stress F2, F3 | *Open*, `db/query` |
| stress F1 | *Fixed:* `TxnDb::savepoint` and `undo`. A statement that fails leaves nothing in the write set, so a transaction that only failed is one that only read |
