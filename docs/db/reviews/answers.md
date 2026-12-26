# Answers to the reviews

By `phase-db-lead`, on the tree with `phase-db-onefile` 30286a93, `-shell` 327f2be9 and `-adversary` 6b857669 merged. `spec.md` has its answers in
place. *Proved* and *fixed* are in the code; *said* is in the documents only; *open* is neither.

| finding | answer |
|---|---|
| K1, K10, S8, A2, R1 | *Proved* from `db::open` to `api`, `session` and `shared`: every `Err` has a cause (`faulty`, `fits`, `has_room`, `too_small`, all ids used; `Sql::because`, for SQL's `TooBig` only since U1 below). `Full` and `TooBig` mean no room, also on a device that may fail and for threads (`past::short`) |
| K2 to K6, F1, F2, F5 | *proved*, with one device |
| K7, F8, A4 | not in `TRUSTED.md`: no premise is added without the owner. `open-questions.md`, 1 to 7 |
| K8 | *Fixed:* write set and read set are cut into runs (`db_txn::runs`), so a key anywhere moves at most 512 entries. *Proved:* the writes and flushes of a commit, `architecture.md`, `costs`. *Fixed and proved* (`phase-db-lead2`): undo records that nobody tells apart become one, so there are at most two more than open transactions (`TxnDb::lemma_layers`); an open transaction is found by binary search, and no call moves the list. Measured: 8000 reads at a snapshot 8000 commits old, 1.57 s before, 12 ms now (`db/kvdb/tests/cost.rs`) |
| K9, X4 | *Fixed* for one entry: `put` of `api` and of SQL's map refuse it, so the statement fails and not the COMMIT |
| X5, O8 | *Said* (`query/semantics.md`, README). A transaction is one record of the log, so what it changes must fit the log: `TooBig` names this and nothing has changed. The ways out: delete in parts, or a longer log (`compact_with`, `.compact N`) |
| R2 | *Said.* Errors are told apart since U1 and U7. That no program can ask `has_room` stays on purpose: it is a true bound but far from tight, so to ask it would refuse transactions that fit. COMMIT answers it exactly, and a refused one changes nothing |
| K12 | *Proved:* `seek` past deletes walks by leaves |
| X3, R6 | *Fixed:* `change::drop_rows` is one walk of a cursor that goes on behind the deleted key. Measured, not proved, to be linear: 1000, 2000, 4000, 8000 rows with an index in 19, 39, 107, 208 ms (before: 0.37, 1.6, 6.4 s) |
| R4 | *Fixed:* `FileDisk` compares a block with the drive when it is first read, not the file at `open` |
| R5 | *Proved:* a leaf is read as an outline that marks long values, and a seek loads the one it returns at most (`seek::with_values`). `db/kvdb/tests/cost.rs` counts the blocks |
| O1 | *Fixed for one's own files:* `Sql::open`, `Database::open_own` and `dbsh` take the time the log needs, with a proved bound on writes and flushes (`store::open_calls`), and rewrite the tables only if the file was made longer. `Database::open`, `Sql::open_checked` and `dbsh --check` still write every page in use through the log |
| O5 | *Proved:* the least log is 5 blocks, `too_small` says so |
| O6 | *Fixed:* the format is `vdbfile5`, and older files are refused, by the format they are in |
| O7 | *Proved* for walks, SQL's among them: `Kv::chunk` bounds the pages of a walk, and reads one long value at most. *Open* for `scan` of `api`, which gives a whole range as one list and says nothing of the pages it read |
| F9 | *Proved:* `commit_lazy` says when it flushed what was before it (`VersionedStore::append`, `TxnDb::commit_lazy`). *Said:* what waits for a `sync` is in memory twice (`pager/interface.md`) |
| O10 | *Open*, and exactly this: on a device that may fail, where the outcome of the last crash is one that no read shows, `Ok` of `open` does not tie the map to the bytes from before; it is a whole database, but no clause says which. `Err` has its cause (`fair`). A device that does not fail has no such case |
| A1 | *Proved:* the log of `past` carries the committed state after each answer, and `left_by` starts from it: an order that leads elsewhere is out |
| A3 | *Fixed:* `api::open` is the checked one |
| A6 | *Fixed:* the gate says itself that a call is inside; the run is a test |
| F3 | *Open:* a second copy of the header (`block-loss-premise`). Not built: it serves only beyond premise 3 (a drive that loses a block it flushed), and to weaken premise 2 for it contradicts `db_disk::ring`, whose single flush rests on each byte being old or new. Which premise holds is the owner's question |
| F6 | *Fixed:* the last clone of a guarded database syncs; `api`, `shared` and `db-guard` say what is lost otherwise |
| F7 | done, with `Err ==> faulty or !fits` kept for `append` |
| Q1 | *Fixed:* a COMMIT that others overtook runs its statements again on what is committed (`dbkv::again`) and conflicts only if an answer would change; `Conflict` is proved to mean just that. Nothing was needed of the executor but its contract, and `Sql::theorem` is as it was |
| Q2 | *Fixed* as far as it can be: `Sql::adopt` takes any file and is proved to take only tables; block 0 says what a file was made for, and `dbsh` looks. `Sql::open` still requires tables without looking, which the README says |
| Q3 | *Proved*, see Q1, and U1 for `TooBig` |
| Q4, Q5, Q6 | *Said*, in the head of `session.rs` |
| Q7 | gone with group commit: `Sql::commit` needs its `sync` |
| X6, stress F2 | *Fixed:* `ORDER BY n` is the n-th column |
| X7 | *Proved:* the costs of joins, sorts and what is held in memory are in `cost.rs` |
| X8 | *Said* in `query/semantics.md` |
| stress F3 | *Fixed:* a comparison is no operand of another without parentheses (`grammar::chained`) |
| stress F1 | *Fixed:* `TxnDb::savepoint` and `undo`. A statement that fails leaves nothing in the write set, so a transaction that only failed is one that only read |

## Second round (`second.md`)

By `phase-db-lead2`.

| finding | answer |
|---|---|
| U1 | *Proved.* `TooBig` of a statement: what `sem` makes of it has an entry whose key or value is too long for the store (`rel::too_long`); of a COMMIT: one of its statements, run again, has (`some_too_long`), or the writes do not fit (`refused`). `SqlMap` finds it at the end of the statement, so nothing was needed of the executor. Neither change of the review fits these clauses. An entry too long for a moment inside a statement is no longer refused |
| U2 | *Fixed and proved* (`phase-db-sql2`): the check of UNIQUE searches only the entries that begin with the new columns; `Meter::asks` lists what was searched, and the `ensures` of `insert_rows` and `replace_rows` have it (`probed`) |
| U3 | *Proved.* `answered`: `Conflict` only if `did_write(script)`: a statement was answered `Done` or `Count` |
| U4 | *Fixed and proved.* What is kept is bounded by `set_limit`, and a transaction that only read goes on past the limit and keeps nothing |
| U5 | *Proved* for `TxnDb::chunk`: `deep()` pages for each search, one search if nothing is hidden. *Open:* `OrderedMap::chunk` does not say it, since the depth is the store's, which changes under a `Reader` while the map it shows stays; so it is no function of the map that the trait speaks of. And the pages of `Outline` are still the store's own count |
| U6 | *Proved.* `Sql::run` has `priced`, from `execute_on` and a `Meter` that `dbkv::stmt` makes: each statement at most `costs`, a COMMIT of a transaction that wrote each once more |
| U7 | *Proved.* `because` names each error: `Full` only without pages or numbers, `TooBig` as above, all others only of a device that may fail, `Io` only of a database that is dead then |
| U8 | *Proved* (`phase-db-onefile`): `place::lemma_no_open` speaks of `open`: a page or a table that is not the version the root leads to makes it refuse the file; `log::lemma_other_gen`, a block left from an earlier use of the log; `Vol::lemma_lost`, a lost flag loses nothing. An old block of the log that is also in the wrong place: *false*, so not provable. Place and generation are 8 bytes side by side, and a CRC of 32 bits is certain for 4; for two places one difference of generations in 2^32 passes. (`lemma_other_gen` was named here before anybody had written it: `docs/rca/2026-12-26-db-cited-lemma.md`) |

## SQL from many threads (`many.md`)

By `phase-db-engine`.

| finding | answer |
|---|---|
| M1 | *Fixed and proved.* `Session::grounded`: without `true` from `run_lazy`, all that the answer rests on is safe, in an open transaction what had committed when it began |
| M2 | *Fixed.* `Reader::copier` gives a `Copying` that is tied to the reader; its type invariant has what `SqlSnap::finish` requires |
| M3 | *Fixed.* The model gets a longer log then |
| M4 | *Fixed.* `Copying::fetch` reads the source, `store` writes the copy, and only the first is a call of the source |
| M5, M6 | *Proved.* `depart_after`, `sync_after`, `close_after` |
| M7 | *Proved.* `sqllives::theorem_safe` and all of `sqllives` need `sound` and not `inv`; `lemma_sql_in_flight` |
| M8 | `check`: *proved*, `scrubbed` of the database at some moment. The others: *said* in `engine.md`, no contract makes a call succeed |
| M9 | *Fixed.* The first model is as long as what the file has on the drive |
| M10 | *Fixed.* Who lands goes first |
| M11 | *Fixed.* `reopen` answers `Whole` or `Short`, and a session that is owed something gets one `Io` |
| M12 | *Fixed.* A panic there is as one in any call: `Io`, `Closed` or `Stuck`, and nobody waits |
| M13, M15, M16 | *Fixed.* Each answer names its own cause |
| M14 | *Fixed.* The database and its number are read under one lock |
| M17 | *Fixed.* Only its COMMIT may have to wait (`Session::firm`) |
| M18 | *Fixed.* Such a call does not reach the database, and changes nothing there |

Found while fixing them: a reader made just after a `run_lazy` could miss that commit, if a flight that left before it landed at the same time. `State::age` counts lazy calls too.
