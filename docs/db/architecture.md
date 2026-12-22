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
| `db/disk` | `db-disk` | the disk premise (`Disk`), checksummed pages, a crash-atomic write-ahead log | `Disk` | `PageStore<D>`, `Wal<D>` |
| `db/disk-file` | `db-disk-file` | plain Rust: `Disk` on a file | std | `Disk` |
| `db/btree` | `dbtree` | B+-tree in fixed pages with alloc and free | its `store::PageStore` | `BTree` |
| `db/pager` | `dbpager` | log + page file + page allocator = atomic page transactions; with the tree on top, `Kv` | `Wal`, `PageStore<D>`, `BTree` | `Kv` |
| `db/txn` | `db-txn` | many open transactions, strictly serializable, crash-consistent | `Kv` | `TxnDb` |
| `db/query` | `db-query` | SQL subset on one ordered map | its `map::OrderedMap` | statements |
| `db/kvdb` | `kvdb` | `OrderedMap` on a `TxnDb` transaction; the composition and the end-to-end theorem | all | the database |

Each layer is proved against a trait, so each is built and verified alone. `dbspec` and `db-disk` need nothing else; every
other crate depends only on the ones above it in this table.

### How crash safety crosses the layers

`Disk`'s ghost `trace` lists every state a device has been in, and `crash_image` which contents a crash there can leave.
`db-disk` states what a crash inside an operation does with `steps(pre, post, p)`. From the pager up, the same fact is a
`dbspec::seams::History<S>`: for each moment, the set of abstract states a crash then recovers to (`None`: unreadable).

- `durable(h, s)`: a crash now recovers `s`. The invariant of every layer between calls.
- `atomic(h0, h1, old, new)`: every moment added between `h0` and `h1` recovers `old` or `new`. The postcondition of every
  mutating call.

A layer that reads its state out of the one below by a function `f` has `hist() == lift(lower.hist(), f)` and gets both
predicates from `dbspec::lift`. Only `db-disk` and the pager reason about crash images.

This is the GoTxn/Perennial split (a journal gives atomic multi-block writes, everything above is sequential code). The
alternative, PoWER (a precondition on each write that its crash states are permitted), checks the same fact at each write
but needs a permission token in every signature, and whoever mints the token at the top is then trusted. The trace puts the
statement in the public `ensures`, where a reader can check it; its price is the termination argument in `TRUSTED.md`.

### Design decisions

1. **`db/`, not `crates/`.** The server's gate fails on a directory in `crates/` it does not list, and may not be edited.
2. **Redo log, no-steal, whole-batch commit**, as SQLite's WAL. A transaction's pages stay in memory until commit; commit
   is one log record and one sync; the page file is written only from the log's committed pages, at a checkpoint.
3. **Single writer below, many transactions above.** The pager runs one batch at a time; `db-txn` keeps open transactions'
   writes and versions in memory. Group commit later merges batches without changing a seam.
4. **Free pages are a linked list through the page file, its head and the high-water mark in page 0** (SQLite's
   freelist). They commit with the tree's pages, so no page leaks across a crash.
5. **Two files, log and pages.** A crash of the pair is any crash image of each at that moment. The pair's order of steps is
   recorded by one small module (`dbpager::duo`), the only code that touches either.
6. **The first I/O error ends the handle** (`dead`). Retrying a failed fsync is unsound on Linux.
7. **SQL is a client of a transaction**, never of pages, so it inherits atomicity, isolation and durability.

### Reconciliation: what each session changes

Merge `phase-db-lead` first; it holds all four branches, in `db/`. Keep working in the new directory.

- **disk**: nothing. `docs/db/TRUSTED.md` is yours in substance; the lead adds the sections above the disk.
- **btree**: (1) `store::PAGE` becomes 4092, the page store's usable size. (2) Export `lemma_unique`: two handles with one
  `root` that satisfy `inv` on the same pages have the same `m@` and `foot@`; recovery reads the map out of the pages by
  `choose`, and this makes the choice the right one.
- **txn**: (1) `Kv::seek` and `dbspec::bytes::is_seek` are new; add `TxnDb::seek(t, from)`, which SQL needs (a scan to the
  end per row is quadratic). Its event is the scan it is equal to: `Scan(from, Some(k + [0]), [(k, v)])`, or
  `Scan(from, None, [])`, so `history` does not change. (2) Your reading of T2 (read-only transactions are serial at their
  snapshot) is adopted.
- **query**: nothing. `OrderedMap` is implemented in `kvdb` over a `TxnDb` transaction, by the lead.

## The end-to-end theorem

For every two devices that satisfy `Disk`, with `kv` the committed map:

- **T1 Durability and atomicity.** Between calls a crash recovers exactly `kv` (`durable`). During a call that commits, it
  recovers `kv` before or after that transaction (`atomic`); no other call changes what a crash recovers.
- **T2 Strict serializability.** `db_txn::history::strictly_serializable(h, s0, s1)` for the history `h` of everything clients
  asked and were answered: some order of exactly the committed transactions, run one by one, gives every answer and the
  current state, and respects real time; transactions that did not commit also saw one state of that order. `Conflict` is
  returned only when something the transaction read was written since it began.
- **T3 Recovery.** `open` on any disk whose crash images all recover returns, if `Ok`, the database `rec(blocks)`,
  durable; a crash during `open` recovers to a state a crash before it could have, so it can be repeated. By
  `crash_consistent`, that state is the serial run of whole transactions that include every acknowledged one.
- **T4 SQL.** Each statement's result and effect are `sem(stmt)` on the relational reading of the transaction's view.
- **T5 Termination.** Every call returns (Verus' `decreases`), so T1 covers a crash inside a call.

Not claimed: a bound on running time or space, progress under contention (a transaction may conflict for ever), or that a
healthy disk never returns `Err` (`DbError` other than `Conflict` is always allowed, and says what did not happen).

## Premises

`TRUSTED.md`.
