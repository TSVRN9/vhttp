# Review of sql-session: SQL text in, `sem` out, down to the disk

At `06ac19e8` (`phase-db-lead`): `kvdb/src/{session,script,rel,stmt,text}.rs`. This is the second pass that `architecture.md` asks for "after `sql-session`". Worst first; the
owner is `phase-db-lead` unless said.

**Verdict.** `Sql::theorem` is the claim the project wanted: whole transactions, one at a time in the order of their commits, give every answer in the log, by `sem`
alone; and what a crash leaves is the committed tables, or after a commit failed with `Io` perhaps that one transaction more. It names no key, version or
transaction number. It is stronger than `crash_consistent` below it: no order is left open. K2 and most of X2 are closed (`SqlMap::finish`, `rel`,
`lemma_rel`: the database a map stores is unique). No bug was found in what it covers.

## Findings

### Q1. Medium: any two writers conflict

A transaction that wrote commits only if nothing was committed since it began. Run, two connections:

    a: BEGIN   b: BEGIN   a: INSERT INTO x ..   b: INSERT INTO y ..   a: COMMIT -> Done   b: COMMIT -> Conflict

They share no table. `TxnDb` below would accept both. The head of `session.rs` says so and gives the reason: that the writes still make a database is not in
the executor's contract. It is sound; for more than one writer it is a lock on the whole database, taken at commit, with the loser's work lost. Do: put it in
the user's documentation now; later give `execute` a contract over what it read (its answer and its writes are the same on every map that agrees there).

### Q2. Medium: `Sql::open` accepts only a file known to be SQL, and nothing checks it

It requires `reopens(m, is_rel)`. `theorem` gives that for a database that `Sql` wrote. The checked `open` of `phase-db-open` ends the like requirement one layer down, and not
this one: that every entry is a schema, a row or an index entry of one. Run: write two keys that are no SQL with `db::Db`, open the file with `Sql::open`: `Ok`, and
statements run on it, with nothing proved of any answer. Do: a check that reads the map once (`stores` is decidable), or a mark in the file that says who wrote it,
which trusts the file. The merge with one-file must also carry the requirement over.

### Q3. Medium: failures without a reason

These verify, one at a time: every `COMMIT` of a transaction that wrote answers `Conflict`; every `BEGIN` answers `Full`, so that no statement outside a transaction works. `answered` says
`Err(e) => e is Store`, and `TxnDb` does say when a conflict is one (`overtaken`). Do: hand that through: `Conflict` only if `a.log().done.len() > at`. The rest is K1.

### Q4. Low: "No call has a precondition but `create` and `open`"

`run` and `connect` require `inv()`. Every call keeps it, so a caller in plain Rust has it, but for one case: a device that panics inside a call, caught with
`catch_unwind`. `api::Database` was built for that (it empties the handle); `Sql` holds a `Db` itself. Do: make `inv` a type invariant and take the database out for the call, as `api.rs` does.

### Q5. Low: connections are never given back, and there is one thread

`connect` adds one to a vector and nothing removes it. A client that goes away inside a transaction keeps old versions until someone sends ROLLBACK on its number.
`Sql` is `&mut`: `shared` and `db-guard` do not cover SQL. Neither is said in the head of the file.

### Q6. Low: what the log does not say

"The transactions explain every answer that was given": a statement outside a transaction is answered by a clause of `run` on `a.tables()`, and nothing says that it enters the log;
so does ROLLBACK. Nothing is lost for a reader who has both, `run` and `theorem`. Over several lives nothing is written down for `Sql` as `lives` does for `Db`: each `open`
begins a new log at `d.tables()`. It follows by hand.

### Q7. Low: `sync` does nothing

`Mvcc::sync` returns `Ok(())`: `Kv::apply` is durable when it returns. So `commit_lazy` is as slow as `commit`, and the mutant that leaves out the `sync` in `Sql::commit` verifies, rightly. If
`group-commit` makes `commit_lazy` lazy, `Sql::left` fails to verify without that `sync`; so the statement is safe. Worth a line at `commit_lazy`, whose name promises more.

From the layers below and still felt here: X3 (`DROP TABLE` quadratic), X4 and X5 (`TooBig` at COMMIT), X6 (`ORDER BY 1`).

## A reader with only TRUSTED.md, again

| the reader's claim | so? |
|---|---|
| SQL text gives what `sem` says, in whole transactions, serially, also after a crash | yes, but `TRUSTED.md` does not list `session`, `script`, `text` or `rel` yet: `log`, `answered`, `left`, `accounts` and `means` must be read |
| the tables found after a crash are the committed ones | yes, if they can be opened; that `open` succeeds is K1 |
| any number of clients at once | connections yes, threads no |
| any file can be opened | the map: on `phase-db-open`; as SQL: no (Q2) |

## Mutants

Eight. Five fail a proof: no check that the snapshot is the newest; every transaction taken for a reader; a connection whose transaction was lost taken for idle; the
transaction in doubt forgotten; the database not given back by `finish`. Three verify: the two of Q3 and that of Q7.
