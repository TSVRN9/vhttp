# Database architecture

An embedded transactional key-value database, crash-safe and serializable, with a SQL subset on top, verified end to end
in Verus. This file is the plan of record; the premises are in `TRUSTED.md` beside it.

## Rules

- Crates live in `db/<dir>` (workspace members `crates/*` and `db/*`), never in `crates/`: the server's gates list that
  directory exactly.
- No escape hatch anywhere, and no `exec_allows_no_decreases_clause`: the crash argument needs every call to terminate.
  The OS is reached through one trait, `db_disk::disk::Disk`, whose contract is the premise; its implementation is the
  one plain-Rust crate, `db-disk-file` (as `crates/os` is for the server).
- `db/verify.sh [dir..]` is the gate: rlimit 4, 5 Z3 seeds, every fn under 8,000,000, no escape hatch, tests.
  `SEEDS=1 db/verify.sh spec` while working.
- A plain `cargo build` erases ghost code, so an import only proofs use needs `#[allow(unused_imports)]` and a `*`, or
  `#[cfg(verus_only)]`.
- `db/spec` is changed only by the lead session. A layer that needs another seam says so in `docs/db/<layer>/interface.md`.

## Layers

| dir | crate | what it is | sees below | offers above |
|---|---|---|---|---|
| `db/spec` | `dbspec` | byte strings and their order, crash histories, serializability, the `Kv` seam; no layer's code | | |
| `db/disk` | `db-disk` | the disk premise (`Disk`), checksummed pages, a crash-atomic write-ahead log | `Disk` | `PageStore`, `Wal`, each on a `Part` of a device |
| `db/disk-file` | `db-disk-file` | plain Rust: `Disk` on a file | std | `Disk` |
| `db/btree` | `dbtree` | B+-tree in fixed pages with alloc and free | its `store::PageStore` | `BTree` |
| `db/pager` | `dbpager` | log + page file + page allocator = atomic page transactions; with the tree on top, `Kv` | `Wal`, `PageStore`, `BTree` | `Kv` |
| `db/txn` | `db-txn` | many open transactions, strictly serializable, crash-consistent | `Kv` | `TxnDb` |
| `db/query` | `db-query` | SQL subset on one ordered map | its `map::OrderedMap` | statements |
| `db/kvdb` | `dbkv` | `OrderedMap` on a `TxnDb` transaction; the composition and the end-to-end theorem | all | `Db`, `create`, `open`, `theorem`, `SqlMap` |

Each layer is proved against a trait, so each is built and verified alone. `dbspec` and `db-disk` need nothing else; every
other crate depends only on the ones above it in this table.

### How crash safety crosses the layers

`Disk`'s ghost `trace` lists every state a device has been in, and `crash_image` which contents a crash there can leave.
`db-disk` states what a crash inside an operation does with `steps(pre, post, p)`. From the pager up, the same fact is a
`dbspec::seams::History<S>`: for each moment, the set of abstract states a crash then recovers to (`None`: unreadable).

- `durable(h, s)`: a crash now recovers `s`, and can. The invariant of every layer between calls, `s` being the state last synced.
- `atomic(h0, h1, old, new)`: every moment added between `h0` and `h1` has an outcome, and each is `old` or `new`. The postcondition of every
  mutating call.

That there is an outcome keeps a record of empty sets, which no device gives, from meeting the contract. It is proved from the
device's states: `disk::Media::some_image`, part of `steps`.

A layer that reads its state out of the one below by a function `f` has `hist() == lift(lower.hist(), f)` and gets both
predicates from `dbspec::lift`. Only `db-disk` and the pager reason about crash images.

This is the GoTxn/Perennial split (a journal gives atomic multi-block writes, everything above is sequential code). The
alternative, PoWER (a precondition on each write that its crash states are permitted), checks the same fact at each write
but needs a permission token in every signature, and whoever mints the token at the top is then trusted. The trace puts the
statement in the public `ensures`, where a reader can check it; its price is the termination argument in `TRUSTED.md`.

### Design decisions

1. **`db/`, not `crates/`.** The server's gate fails on a directory in `crates/` it does not list, and may not be edited.
2. **Redo log, no-steal, whole-batch commit**, as SQLite's WAL. A transaction's pages stay in memory until commit; commit
   is one log record and one sync; the page file is written only from the log's committed pages (whole, or what makes them of what the log has already), at a checkpoint.
3. **Single writer below, many transactions above.** The pager runs one batch at a time; `db-txn` keeps open transactions'
   writes and versions in memory. Many `commit_lazy` and one `sync` are one log write (group commit).
4. **Free pages are a linked list through the page file, its head and the high-water mark in page 0** (SQLite's
   freelist). They commit with the tree's pages, so no page leaks across a crash.
5. **One file: header, log, pages.** SQLite keeps its log in a second file and has to bind the two by salts and naming; a backup or a rename
   can part them. Here they are one device, so a crash finds one of the states in the device's own `trace`, and nothing has to be said of
   pairs. `dbpager::duo` is the only code that touches the device.
6. **The first I/O error ends the handle** (`dead`). Retrying a failed fsync is unsound on Linux.
7. **SQL is a client of a transaction**, never of pages, so it inherits atomicity, isolation and durability.

### Reconciliation: what each session changes

Merge `phase-db-lead` first; it holds all the branches, in `db/`. Keep working in the new directory. Done so far: `PAGE` 4092,
`lemma_unique`, `seek` in `Kv` and `TxnDb`, everything moved from `crates/` to `db/`.

- **disk**: nothing.
- **btree**: `PageStore` has a `Base` type and `base()`, which every operation keeps: without it a caller learns nothing about the
  committed state after a tree operation. Keep it when the crate changes.
- **txn**: `TxnDb::store`, `Mvcc::kv` and their lemmas are new (specs only), so the theorem can name the devices. Nothing else.
- **query**: give `map::OrderedMap` the same `type Base; spec fn base(&self)`, kept by every operation. Without it a statement's
  contract says the transaction's view is right and nothing about the rest of the database behind the map (task `sql-session`).

## The end-to-end theorem

For every device that satisfies `Disk`, with `kv` the committed map:

- **T1 Durability and atomicity.** Between calls, whatever a crash leaves can be opened, and holds what the first transactions of the
  serial order, all synced ones among them, lead to: each whole, in the order that explains every answer. While no call has failed with
  `Io` it is exactly the committed state, since `Mvcc` syncs every commit; a store that defers the flush would leave a state no older than
  the last sync. During a call the same holds of the history before or after it. Over any number of lives, crashes while opening and
  failed `open`s included, the state found is what the transactions kept from each life lead to, life after life, from the first state.
  *Proved:* `dbkv::db::theorem`, `lemma_power_in_call`, `lemma_power_in_commit`; `dbkv::lives::theorem_lives`, and `lives::lemma_in_open`,
  `lemma_at_rest`, `lemma_in_call`, `lemma_in_commit`, which say that real runs are such lives; `example::three_lives` uses them on one.
- **T2 Strict serializability.** `db_txn::history::strictly_serializable(h, s0, s1)` for the history `h` of everything clients
  asked and were answered: some order of exactly the committed transactions, run one by one, gives every answer and the
  current state, and respects real time; transactions that did not commit also saw one state of that order. `Conflict` is
  returned only when something the transaction read was written since it began. *Proved:* `theorem`.
- **T3 Recovery.** `open` on a device whose every crash outcome is a database returns, if `Ok`, one of those outcomes. A crash
  while it runs, or after it returned `Err`, is no worse than the one before (`harmless`), so it can be repeated; on `Err` the device comes
  back. The device's trace only grows. `theorem` says that a device this database wrote is such, `lives::theorem_lives` that so it
  goes on over any number of lives. On any other bytes `open` returns a whole database or an error. It fails only if the device can, or the
  bytes are no database. *Proved:* `dbkv::db::open`, `lemma_reopened`.
- **T4 SQL.** Each statement's result and effect are `sem(stmt)` on the relational reading of the transaction's view. *Proved*
  over any `OrderedMap` (`db_query::exec::execute`) and over the whole stack (`dbkv::session::Sql::theorem`): the committed transactions,
  one at a time in commit order through `sem`, explain every answer and lead to the tables there are; a crash leaves those tables, or
  those with the transaction whose COMMIT was under way, or, when its flush failed, those without the last one (`Sql::torn`). A COMMIT after others is refused only if, run now, a
  statement of the transaction would get another answer (`dbkv::again`): validation by running again, by answers and not by keys, which asks
  nothing new of the executor. A read set in the executor's contract would validate faster, but refuse more.
- **T5 Termination.** Every call returns (Verus' `decreases`), so T1 covers a crash inside a call. *Proved* by construction.

Not claimed: progress under contention (a transaction may conflict for ever), or a bound on the time spent in memory. Every `Err` but `Conflict` has a cause that
the contract names: the device may fail, a key is over 511 bytes or a value over 2^30, all transaction numbers are used, or the writes of the
transaction do not fit the log or the file, which is found at COMMIT.

## Premises

`TRUSTED.md`. `open-questions.md` has what the proofs use and it does not say; the owner decides.

## Work plan

Each section is one session's task and can be handed over as it is. Common to all: branch from the lead's branch; the rules at the
top of this file; write every specification before its body; no escape hatch; rlimit 4 and every fn under 8,000,000 on 5 seeds
(`db/verify.sh`); docs in `docs/db/<crate>/`; report what is proved and what is not. `next.md` has the order.

### sql-executor

**Done** (`db/query`; `query/interface.md`). `exec::execute` returns what `sem::sem_text` gives and leaves the map holding exactly the database
that it gives (`layout::stores`); a statement that fails for a reason of its own leaves the view unchanged; `OrderedMap::base` is kept.
`dbkv::sql::SqlMap` implements `OrderedMap` on a transaction, `base` being all of the database but what the transaction does in it.

### sql-session

**Done** (`dbkv::session`, `script`, `rel`, `text`, `stmt`). `Sql::run(connection, text, parameters)` on any number of connections;
`Sql::theorem` is T4 over the whole stack, `Sql::lemma_power_in_call` the same inside a call. Decisions:

- *A statement that fails for a reason of SQL changes nothing and leaves the transaction open*, as in SQLite and MySQL, not aborted as in
  PostgreSQL: `sem` gives the statement's effect whole, so there is nothing half done to protect the client from.
- *When the store fails in a statement the transaction is rolled back*, and the connection refuses all but ROLLBACK and COMMIT (which answers
  that it was rolled back). Else the client's next statement would run by itself, outside the transaction it was meant for.
- *A transaction that others overtook is run again* (`dbkv::again`, T4). The key-value layer would let more pass without that. But that the
  tables stay tables (`is_rel`) when two transactions that read apart are put one after the other is a fact about what the executor
  reads, which its contract does not state. Stating it (the executor's result depends on the map only at the keys it read) would lift this.
- *Every COMMIT is synced.* `commit_lazy` then `sync`, so an answer `done` is on disk.
- *What is kept for running again has a limit* (`Sql::set_limit`, 64 MiB at first), counted by `weight` from the statements and their answers, and proved to be what is kept. A transaction that
  wrote nothing is never run again, so past the limit it drops what it kept and reads on; if it then writes it gets `Limit`. `BEGIN READ ONLY` would say the same in the
  grammar; the limit needs no new statement and bounds writers too. Conflicting at COMMIT instead would tell the client late, and make `Conflict` mean two things.
- *It is run again once.* The database is one caller's during COMMIT, so nothing can overtake the second run, and there is no third. `priced` has the work.
- *An entry too long is found at the end of the statement* (`SqlMap::finish`): it is then one of the database that the statement makes by `sem`, so the error has a cause that can be said without the
  executor (`rel::too_long`), and the executor's contract stays as it is.

### checked-api

- **Crate:** `db/kvdb`, new file `src/api.rs`.
- **Deliverable:** the API a plain-Rust program should call. Verus preconditions are not checked for such a caller: today
  `get` on an ended transaction or a dead database is out of contract. `Database<D>` wraps `Db` with a type invariant (`db.inv()`),
  and every call checks `is_dead` and `is_active` and returns `Err(Closed)` or `Err(NoTxn)`. `Drop` needs nothing.
- **Proofs:** every method has no `requires`; its `ensures` are `TxnDb`'s, or `Err` with nothing changed. `open` checks the whole file.
- **Done** (`kvdb/api.md`).
- **Depends on:** nothing.

### open-any-file

- **Crate:** `db/pager` (`src/check.rs`, `kv.rs`), `db/kvdb` (`open`).
- **Done**: `dbkv::db::open` and `TreeKv::open` have no precondition; the ones that need it are `open_known`. See
  `pager/interface.md`, "Opening any file". What was asked:
- **Deliverable:** `TreeKv::open_checked`: no precondition but `ready()`; walks the tree and the free list and returns `Err(Corrupt)` when
  the pages are not a database.
- **Proofs:** `Ok(k)` implies `has_db` of the recovered pages, hence `wf`; on a device this database wrote, `Err` only if a read failed.
  Needs in `db/btree` an exec checker for `holds` (visit each page once, bounds and fill checked, a seen-set for `foot`).
  `Vol::open` and `Wal::open` must drop their preconditions the same way or justify them.
- **Depends on:** nothing. Removes a paragraph of `TRUSTED.md`.

### one-file (done)

- `db_disk::part::Part`, a range of blocks: `Log`, `Wal` and `PageStore` hold their part and get the device with each call. `duo` is the file:
  header, log, pages. `dbkv::db::theorem` speaks of `device(db)`, whose `trace` is the past. How and why: `disk/design.md`, "One file".

### block-loss-premise

- **Crate:** `db/disk` (`disk.rs`, `log.rs`, `wal.rs`, `page.rs`), `db/pager` (`vol.rs`), `docs/db/TRUSTED.md`.
- **Deliverable:** the crash rule weakened from "each byte in flight is old or new" to "a 4096-byte block in flight holds anything", as
  `docs/db/disk/design.md` shows to be enough: the commit flag alone in its block.
- **Since then:** reads after a crash need not agree (`Media::loose`), which the older proof assumed.
- **Proofs:** all that stand now, on the weaker `Media`. The page file needs nothing new: a page in flight is still in the log.
- **Depends on:** after `one-file`, which rewrites the same files.

### page-table (done)

- `dbpager::table` (pages by number, a hash table) for the pages the log holds and those a transaction changed, and `dbpager::cache`, a bounded
  cache of pages read. `TreeKv::lemma_held`: between calls no more pages are in memory than the log has blocks, whatever the size of the file,
  and the cache's 2048 at most. `dbpager::grow`: the file can be made longer between two lives. How and why: `pager/interface.md`.

### group-commit (done)

- `Kv::append` is visible at once, `Kv::sync` makes all of it durable. `commit_lazy` touches the device only when the log is full. A crash then returns to
  `Kv::synced()`, exactly, and one inside `sync` to that or to `view()`. `TxnDb::waiting()` counts the commits a crash can take back.
- `theorem`'s last clause, "exactly the committed state", was true of every live database only because each commit was synced by itself. It
  now has the condition `waiting() == 0`, which `sync` and `commit` establish and which a history shows (`all_synced`, `lemma_none_waits`). The
  other clauses are as they were.
- A flush runs outside the lock of `dbkv::shared` (`kvdb/threads.md`, "A flush beside everything else").

### large-values

- **Done**: `dbtree::big::BigTree`, values up to 2^30 bytes, which `TreeKv` uses. `btree/interface.md`. A value must still fit in
  the log with the rest of its transaction, and in memory. What was asked:
- **Crate:** `db/btree` (overflow pages) or a layer in `db/pager` between `TreeKv` and `Kv`.
- **Deliverable:** values beyond 1018 bytes less the key (now `TooBig`), up to a stated limit, in chains of pages (SQLite) that the entry
  points to; keys stay at most `MAX_KEY`.
- **Proofs:** `BTree`'s contracts with a larger `fits`; `holds` and `lemma_unique` cover the chains, so no page leaks; page reads bounded
  by the value's length.
- **Depends on:** nothing.

### secondary-indexes

**Done** (`db/query`; `query/semantics.md`, "Indexes"). `CREATE INDEX` and `DROP INDEX`; every statement keeps the entries exactly those of
the rows (part of `stores`); predicates on a prefix of an index or of the primary key become a walk of a range by `cursor::Cursor`, in joins too. Results
are equal to `sem`, and `blind::lemma_indexes_do_not_show` says that `sem` does not depend on the indexes. Left: `UNIQUE` indexes, statistics.

### costs

- **Crate:** `db/pager`, `db/kvdb`.
- **Deliverable:** page reads and device writes per call, bounded in the `ensures`. `BTree` already counts `reads()` and `writes()`, and `Pager`
  carries the counters (`ghost_reads`, `ghost_writes`) but its callers drop them.
- **Proofs:** `get`: at most `lg(n) + 1` page reads; a commit of `w` pages without checkpoint: at most `ceil((4104 w + 4) / 4076) + 1` block writes and
  two flushes; a checkpoint at most one write per page in the log.
- **Depends on:** after `page-table`.

### threads

- **Crate:** `db/kvdb` (`src/shared.rs`).
- **Deliverable:** `Shared`: the database behind a lock, `Send + Sync + Clone`, with a transaction handle that aborts on drop.
- **Proofs:** with `vstd`'s `RwLock` and its predicate `db.inv()`; the history is in the order the calls took the lock, so
  `strictly_serializable` carries over. `vstd` trusts `std`'s atomics under its lock; name that in `TRUSTED.md`.
- **Depends on:** `checked-api`. **Done** (`kvdb/threads.md`; the handle that aborts on drop is `db/guard`).

### shell-and-bench

- **Crate:** `db/cli`, plain Rust, no proofs.
- **Deliverable:** a command-line shell on a file (SQL when it exists, `get/put/scan` before), and a benchmark: commits per second, point
  reads, scans, open time against log length, file against SQLite with `synchronous=FULL`. Numbers in `docs/db/bench.md`; the three
  worst costs named.
- **Depends on:** `checked-api`.

### adversary

- **Crate:** tests and docs only; `docs/db/reviews/`.
- **Deliverable:** does the theorem say what it seems to? (1) Mutants: break each layer in ten places (skip a flush, skip validation, leak a
  page, apply half a batch, swap order of log and page file) and record that a proof fails, not only a test. (2) Weaken each
  `requires` and assumption of `Disk` in turn and record what fails; a premise nothing needs goes. (3) A reader who has
  only the files `TRUSTED.md` lists writes down what is claimed, and compares.
- **Depends on:** nothing; again after `sql-session`.
