# Next: from here to a usable database

Where it stands: disk, log, tree, pager, transactions and their composition are proved. `db/kvdb` is an embedded key-value database with
strictly serializable transactions, crash-safe down to the disk premise by one theorem (`dbkv::db::theorem`). SQL is not on it yet.

Each task is written out in `architecture.md` under its name; that section is what to hand over.

| order | task | who | files | interface it fills |
|---|---|---|---|---|
| now | `sql-executor` | `phase-db-exec` | `db/query/src/*` | `execute` on `map::OrderedMap` |
| now | `checked-api`, then `threads` | `phase-db-api` | `db/kvdb/src/{api,shared}.rs` | a database plain Rust can call without preconditions |
| now | `open-any-file` | `phase-db-open` | `db/btree`, `db/pager/src/{check,kv,vol}.rs` | `open` without a precondition |
| now | `one-file` | `phase-db-onefile` | `db/disk`, `db/pager/src/duo.rs` | the same `Kv`, one device |
| now | `adversary` | `phase-db-adversary` | `docs/db/reviews/` | none |
| now | `costs`, integration | `phase-db-lead` | `db/spec`, `db/txn`, `db/pager/src/{pager,redo}.rs`, `db/kvdb/src/{db,lives,example}.rs` | bounds in the `ensures` |
| after `sql-executor` | `sql-session` | `phase-db-lead` | `db/kvdb/src/session.rs` | T4 over the whole stack: SQL text in, `sem` out |
| after `sql-executor` | `secondary-indexes` | | `db/query/src/*` | none new |
| after `checked-api` | `shell-and-bench` | | `db/cli` | the outside |
| after `one-file` | `page-table`, then `group-commit`; `block-loss-premise` | | `db/pager/src/*`, `db/disk/src/*` | contracts kept |
| any time | `large-values` | | `db/btree/src/*` | `BTree` with a larger `fits` |

The review of the statements (`reviews/spec.md`) is answered; `open-questions.md` has what only the owner can decide. New for whoever
merges: `open` of `Duo`, `Vol`, `Pager`, `TreeKv` and `dbkv::db` returns `NotOpened` (error, devices, past) on `Err`; `disk::steps` also says that
each state has a crash image (`lemma_steps_write` and `lemma_steps_flush` add one device call with it); `durable` and `atomic` say that each
moment has an outcome.

`open-any-file` and `one-file` both touch `Vol::open`: whoever finishes second merges. A usable SQL database is the first
three rows of "now" and `sql-session`; the rest is speed, size and less trust.
