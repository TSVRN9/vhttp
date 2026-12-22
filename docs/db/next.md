# Next: from here to a usable database

Where it stands: disk, log, tree, pager, transactions and their composition are proved. `db/kvdb` is an embedded key-value database with
strictly serializable transactions, crash-safe down to the disk premise by one theorem (`dbkv::db::theorem`), in one file. SQL is not on it yet.

Each task is written out in `architecture.md` under its name; that section is what to hand over.

| order | task | files | interface it fills |
|---|---|---|---|
| now | `sql-executor` (runs on `phase-db-query`) | `db/query/src/*` | `execute` on `map::OrderedMap` |
| now | `checked-api` | `db/kvdb/src/api.rs` | a database plain Rust can call without preconditions |
| now | `adversary` | `docs/db/reviews/` | none |
| after `sql-executor` | `sql-session` | `db/kvdb/src/session.rs` | T4 over the whole stack: SQL text in, `sem` out |
| after `sql-executor` | `secondary-indexes` | `db/query/src/*` | none new |
| after `checked-api` | `shell-and-bench`, `threads` | `db/cli`, `db/kvdb/src/shared.rs` | the outside |
| after `one-file` | `page-table`, then `group-commit`, `costs`; `block-loss-premise` | `db/pager/src/*`, `db/disk/src/*` | contracts kept |

Done on `phase-db-open`, on top of `one-file`: `open-any-file` (`dbkv::db::open` has no precondition; `open_known` is the fast one) and
`large-values` (`dbtree::big`, values up to 2^30 bytes). `db/kvdb/src/api.rs` still has the tree's limit of 1018 bytes an entry
(`dbtree::node::MAX_ENTRY`): once merged its test for `TooBig` should be `dbtree::big::fits`. A usable SQL database is the first
three rows of "now" and `sql-session`; the rest is speed, size and less trust.
