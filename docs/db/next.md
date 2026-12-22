# Next: from here to a usable database

Where it stands: disk, log, tree, pager, transactions and their composition are proved. `db/kvdb` is an embedded key-value database with
strictly serializable transactions, crash-safe down to the disk premise by one theorem (`dbkv::db::theorem`). SQL is not on it yet.

Each task is written out in `architecture.md` under its name; that section is what to hand over.

| order | task | files | interface it fills |
|---|---|---|---|
| now | `sql-executor` (runs on `phase-db-query`) | `db/query/src/*` | `execute` on `map::OrderedMap` |
| now | `checked-api` | `db/kvdb/src/api.rs` | a database plain Rust can call without preconditions |
| now | `open-any-file` | `db/btree/src/check.rs`, `db/pager/src/{check,kv,vol}.rs` | `open` without a precondition |
| now | `one-file` | `db/disk/src/part.rs`, `db/pager/src/duo.rs` | the same `Kv`, one device |
| now | `adversary` | `docs/db/reviews/` | none |
| after `sql-executor` | `sql-session` | `db/kvdb/src/session.rs` | T4 over the whole stack: SQL text in, `sem` out |
| after `sql-executor` | `secondary-indexes` | `db/query/src/*` | none new |
| after `checked-api` | `shell-and-bench`, `threads` | `db/cli`, `db/kvdb/src/shared.rs` | the outside |
| after `one-file` | `page-table`, then `group-commit`, `costs`; `block-loss-premise` | `db/pager/src/*`, `db/disk/src/*` | contracts kept |
| any time | `large-values` | `db/btree/src/*` | `BTree` with a larger `fits` |

`open-any-file` and `one-file` both touch `Vol::open`: whoever finishes second merges. A usable SQL database is the first
three rows of "now" and `sql-session`; the rest is speed, size and less trust.
